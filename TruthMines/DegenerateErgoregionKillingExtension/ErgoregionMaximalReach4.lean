module

public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionCompleteOrbits4

/-!
# Maximal Rotational Extension Domain, Federer Exterior Normal Cones, and Boundary Unit-Timelike Flow

Formalizes Subsection 4.1 and the Subsection 4.2 geometric foundations of Radu
(`arXiv:2609.23872v3`, pages 30–36) on any smooth
(`C^∞`, non-analytic) 4D stationary pure-vacuum exterior `S : RotatingDegenerateVacuumExterior4`
equipped with a validated degenerate (`κ = 0`) collar convexity package
`P : DegenerateCollarConvexityPackage4 S`:

1. **Short `T`-Orthogonal Null Geodesic Convexity of `H_0` and Relative Excision** (Lemma 4.1):
   Strict `T`-null convexity of `P.σ` on the collar annulus `P.V_ann` yields a positive Euclidean
   arclength threshold `ε_0 > 0` below which every `T`-orthogonal null geodesic in `E` with
   endpoints projecting into `H_0 = S.closedErgoregion3 \ P.C_plus` remains in `π⁻¹(H_0)`, with
   stability under arbitrary intersections and relative excisions `H \ (V \ C)`.
2. **Zorn Maximal Rotational Extension `(H, Z, Φ) ∈ ℱ`** (§4.1, `(4.9)–(4.11)`):
   Constructs a maximal compact obstruction set `H ⊆ H_0` (`H_0 ∩ S.ergosurface3 ⊆ H`) whose
   complement `W_H = P.C_plus ∪ ((D_0 \ H) ∩ S.openErgoregion3)` is connected and carries a
   complete effective `2π`-periodic `T`-commuting Killing flow `(Z, Φ)` extending `S.Z_col`.
3. **Federer Positive-Reach Exterior Normal Cones, 3D Geodesic BVP, and Boundary Unit-Timelike Flow**
   (§4.2 Foundations):
   Proves Federer's positive-reach exterior normal-cone characterization (`(4.14)`, `(4.26)–(4.27)`),
   3D Lorentzian orthonormal frames and short geodesic boundary-value problem with quadratic
   chord/midpoint estimates, compact complete-orbit containment `(4.15)`, and ball-boundary
   Lipschitz/Taylor limits `(4.16)–(4.20)` for the pulled-back unit `h_L`-timelike flow.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 1. Short `T`-orthogonal null geodesic convexity and Zorn maximal extension (Radu §4.1) -/

/-- Compact truncated closed ergoregion `D_0 = {q ∈ S.Q | g(T, T)(0, q) ≥ 0} \ P.C_minus`. -/
def collarD0 (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) : Set Vec3 :=
  S.closedErgoregion3 \ P.C_minus

/-- Initial compact complement `H_0 = {q ∈ S.Q | g(T, T)(0, q) ≥ 0} \ P.C_plus`. -/
def collarH0 (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) : Set Vec3 :=
  S.closedErgoregion3 \ P.C_plus

lemma collarH0_subset_collarD0 (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) :
    collarH0 S P ⊆ collarD0 S P := by
  intro q hq
  refine ⟨hq.1, fun hcm => hq.2 ?_⟩
  exact P.closure_C_minus_sub ⟨subset_closure hcm, hq.1.1⟩

lemma isCompact_collarD0 (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) :
    IsCompact (collarD0 S P) :=
  P.D0_compact

lemma isCompact_collarH0 (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) :
    IsCompact (collarH0 S P) :=
  P.H0_compact

/-- Euclidean-arclength `T`-orthogonal `g`-null geodesic segment `(γ, v)` on `[a, b]` in `E = ℝ × S.Q`. -/
structure IsEuclidUnitTOrthNullGeodOn4
    (S : RotatingDegenerateVacuumExterior4) (a b : ℝ) (γ v : ℝ → Vec4) : Prop where
  le_endpoints : a ≤ b
  in_exterior : ∀ s ∈ Icc a b, γ s ∈ stationaryCylinder4 S.Q
  deriv_pos : ∀ s ∈ Icc a b, ∀ μ : Fin 4, HasDerivAt (fun r => γ r μ) (v s μ) s
  deriv_vel : ∀ s ∈ Icc a b, ∀ μ : Fin 4,
    HasDerivAt (fun r => v r μ) (euclidGeodAccelVec4 S.g (γ s) (v s) μ) s
  unit_speed : ∀ s ∈ Icc a b, euclidSq4 (v s) = 1
  null_vel : ∀ s ∈ Icc a b, quadForm4 (S.g (γ s)) (v s) = 0
  orth_T : ∀ s ∈ Icc a b, bilinForm4 (S.g (γ s)) (stationaryVec4 (γ s)) (v s) = 0

lemma IsEuclidUnitTOrthNullGeodOn4.mono
    {S : RotatingDegenerateVacuumExterior4} {a b a' b' : ℝ} {γ v : ℝ → Vec4}
    (h : IsEuclidUnitTOrthNullGeodOn4 S a b γ v)
    (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b) :
    IsEuclidUnitTOrthNullGeodOn4 S a' b' γ v := by
  have hsub : Icc a' b' ⊆ Icc a b := fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩
  exact
    { le_endpoints := hab'
      in_exterior := fun s hs => h.in_exterior s (hsub hs)
      deriv_pos := fun s hs => h.deriv_pos s (hsub hs)
      deriv_vel := fun s hs => h.deriv_vel s (hsub hs)
      unit_speed := fun s hs => h.unit_speed s (hsub hs)
      null_vel := fun s hs => h.null_vel s (hsub hs)
      orth_T := fun s hs => h.orth_T s (hsub hs) }

lemma IsEuclidUnitTOrthNullGeodOn4.mem_closedErgoregion3
    {S : RotatingDegenerateVacuumExterior4} {a b : ℝ} {γ v : ℝ → Vec4}
    (h : IsEuclidUnitTOrthNullGeodOn4 S a b γ v) {s : ℝ} (hs : s ∈ Icc a b) :
    spatialProj4 (γ s) ∈ S.closedErgoregion3 := by
  have hQ : spatialProj4 (γ s) ∈ S.Q := h.in_exterior s hs
  have hΩ : spatialProj4 (γ s) ∈ S.Ω₃ := S.Q_sub_Ω₃ hQ
  refine ⟨hQ, ?_⟩
  rw [← S.killingNorm_stationary_spacetimePoint4_eq hΩ (γ s 0), spacetimePoint4_eta]
  by_contra hlt
  push Not at hlt
  have hlor : IsLorentzianMatrix4 (S.g (γ s)) := S.vacuum.lorentzian (γ s) hΩ
  have hv0 : v s = 0 :=
    eq_zero_of_timelike_orth_causal4 hlor hlt (le_of_eq (h.null_vel s hs)) (h.orth_T s hs)
  have hu := h.unit_speed s hs
  rw [hv0] at hu
  unfold euclidSq4 euclidSqFin at hu
  simp at hu

lemma IsEuclidUnitTOrthNullGeodOn4.continuousOn_spatialProj
    {S : RotatingDegenerateVacuumExterior4} {a b : ℝ} {γ v : ℝ → Vec4}
    (h : IsEuclidUnitTOrthNullGeodOn4 S a b γ v) :
    ContinuousOn (fun s => spatialProj4 (γ s)) (Icc a b) := by
  refine continuousOn_pi.mpr fun i s hs => ?_
  exact (h.deriv_pos s hs i.succ).continuousAt.continuousWithinAt

lemma IsEuclidUnitTOrthNullGeodOn4.dist_spatialProj_le
    {S : RotatingDegenerateVacuumExterior4} {a b : ℝ} {γ v : ℝ → Vec4}
    (h : IsEuclidUnitTOrthNullGeodOn4 S a b γ v)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) :
    dist (spatialProj4 (γ s₁)) (spatialProj4 (γ s₂)) ≤ |s₁ - s₂| := by
  rw [dist_pi_le_iff (abs_nonneg _)]
  intro i
  rw [Real.dist_eq]
  have hv_le1 : ∀ s ∈ Icc a b, |v s i.succ| ≤ 1 := by
    intro s hs
    have hsq : (v s i.succ) ^ 2 ≤ 1 := by
      rw [← h.unit_speed s hs]
      exact Finset.single_le_sum (f := fun μ : Fin 4 => (v s μ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i.succ)
    have habs := Real.sqrt_le_sqrt hsq
    simpa [Real.sqrt_sq_eq_abs] using habs
  rcases le_total s₁ s₂ with h12 | h21
  · have hsub : Icc s₁ s₂ ⊆ Icc a b := fun s hs => ⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => γ s i.succ) (f' := fun s => v s i.succ) (C := 1)
      (fun s hs => (h.deriv_pos s (hsub hs) i.succ).hasDerivWithinAt)
      (fun s hs => by simpa [Real.norm_eq_abs] using hv_le1 s (hsub hs))
      (convex_Icc s₁ s₂) (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)
    simpa [Real.norm_eq_abs, spatialProj4, abs_sub_comm] using hmvt
  · have hsub : Icc s₂ s₁ ⊆ Icc a b := fun s hs => ⟨hs₂.1.trans hs.1, hs.2.trans hs₁.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => γ s i.succ) (f' := fun s => v s i.succ) (C := 1)
      (fun s hs => (h.deriv_pos s (hsub hs) i.succ).hasDerivWithinAt)
      (fun s hs => by simpa [Real.norm_eq_abs] using hv_le1 s (hsub hs))
      (convex_Icc s₂ s₁) (left_mem_Icc.mpr h21) (right_mem_Icc.mpr h21)
    simpa [Real.norm_eq_abs, spatialProj4] using hmvt

/-- Short `T`-orthogonal null geodesic convexity of a spatial set `K ⊆ Vec3` at Euclidean-arclength
scale `ε₀` (Radu `(4.3)–(4.4)`). -/
def IsShortTNullGeodConvex3
    (S : RotatingDegenerateVacuumExterior4) (ε₀ : ℝ) (K : Set Vec3) : Prop :=
  ∀ {a b : ℝ} {γ v : ℝ → Vec4},
    IsEuclidUnitTOrthNullGeodOn4 S a b γ v →
    b - a < ε₀ →
    spatialProj4 (γ a) ∈ K →
    spatialProj4 (γ b) ∈ K →
    ∀ s ∈ Icc a b, spatialProj4 (γ s) ∈ K

/-- One-dimensional interior local-minimum second-derivative test on `(a, b)`. -/
lemma deriv2_nonneg_of_interior_min
    {a b s₀ : ℝ} {f df ddf : ℝ → ℝ}
    (hs₀ : s₀ ∈ Ioo a b)
    (hmin : ∀ s ∈ Icc a b, f s₀ ≤ f s)
    (hdf : ∀ s ∈ Icc a b, HasDerivAt f (df s) s)
    (hddf : ∀ s ∈ Icc a b, HasDerivAt df (ddf s) s)
    (hcont : ContinuousAt ddf s₀) :
    df s₀ = 0 ∧ 0 ≤ ddf s₀ := by
  have hs₀_Icc : s₀ ∈ Icc a b := ⟨le_of_lt hs₀.1, le_of_lt hs₀.2⟩
  have hloc : IsLocalMin f s₀ :=
    Filter.eventually_of_mem (Icc_mem_nhds hs₀.1 hs₀.2) fun s hs => hmin s hs
  have hdf0 : df s₀ = 0 := hloc.hasDerivAt_eq_zero (hdf s₀ hs₀_Icc)
  refine ⟨hdf0, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ_pos, hneg⟩ :=
    Metric.eventually_nhds_iff.mp ((tendsto_order.mp hcont.tendsto).2 0 hlt)
  let r : ℝ := min (δ / 2) (min (s₀ - a) (b - s₀) / 2)
  have hr_pos : 0 < r :=
    lt_min (half_pos hδ_pos) (half_pos (lt_min (sub_pos.mpr hs₀.1) (sub_pos.mpr hs₀.2)))
  have hr_lt_δ : r < δ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hs_r_Icc : s₀ + r ∈ Icc a b := by
    have h1 : r ≤ min (s₀ - a) (b - s₀) / 2 := min_le_right _ _
    have h2 : min (s₀ - a) (b - s₀) ≤ b - s₀ := min_le_right _ _
    exact ⟨by linarith [hs₀.1], by linarith⟩
  have hsub_Icc : Icc s₀ (s₀ + r) ⊆ Icc a b :=
    fun s hs => ⟨hs₀_Icc.1.trans hs.1, hs.2.trans hs_r_Icc.2⟩
  have hddf_neg_on : ∀ s ∈ Icc s₀ (s₀ + r), ddf s < 0 := by
    intro s hs
    apply hneg
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2, hr_lt_δ]
  have hdf_anti : StrictAntiOn df (Icc s₀ (s₀ + r)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc s₀ (s₀ + r))
      (fun s hs => (hddf s (hsub_Icc hs)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Icc s₀ (s₀ + r) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    rw [(hddf s (hsub_Icc hs_cc)).deriv]
    exact hddf_neg_on s hs_cc
  have hf_anti : StrictAntiOn f (Icc s₀ (s₀ + r)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc s₀ (s₀ + r))
      (fun s hs => (hdf s (hsub_Icc hs)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Icc s₀ (s₀ + r) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    rw [(hdf s (hsub_Icc hs_cc)).deriv]
    have hlt_df := hdf_anti ⟨le_rfl, le_of_lt (lt_add_of_pos_right s₀ hr_pos)⟩ hs_cc hs.1
    linarith [hdf0]
  have hs_lt_sr : s₀ < s₀ + r := lt_add_of_pos_right s₀ hr_pos
  have hlt_f := hf_anti ⟨le_rfl, le_of_lt hs_lt_sr⟩ ⟨le_of_lt hs_lt_sr, le_rfl⟩ hs_lt_sr
  linarith [hmin (s₀ + r) hs_r_Icc]

/-- **Superlevel Convexity along `T`-Orthogonal Null Geodesics** (Radu `(4.7)`):
if `f : Vec4 → ℝ` is smooth on `ℝ × V` (`V ⊆ S.Q` open) and `fun y => f y - f x` is strictly
`T`-null convex at every `x ∈ ℝ × V`, then every Euclidean-arclength `T`-orthogonal null geodesic
`(γ, v)` on `[a, b]` remaining in `ℝ × V` satisfies `min(f(γ a), f(γ b)) ≤ f(γ s)` for all
`s ∈ [a, b]`. -/
lemma superlevel_of_strict_T_null_convex_along_geod4
    (S : RotatingDegenerateVacuumExterior4)
    {V : Set Vec3} (hV_open : IsOpen V) (hV_sub_Q : V ⊆ S.Q)
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V))
    (hf_conv : ∀ x ∈ stationaryCylinder4 V,
      IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun y => f y - f x) x)
    {a b : ℝ} {γ v : ℝ → Vec4}
    (hgeo : IsEuclidUnitTOrthNullGeodOn4 S a b γ v)
    (hγ_V : ∀ s ∈ Icc a b, spatialProj4 (γ s) ∈ V)
    {δ : ℝ} (ha : δ ≤ f (γ a)) (hb : δ ≤ f (γ b)) :
    ∀ s ∈ Icc a b, δ ≤ f (γ s) := by
  have hUV_open : IsOpen (stationaryCylinder4 V) := isOpen_stationaryCylinder4 hV_open
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hdet : ∀ x ∈ stationaryCylinder4 S.Ω₃, (S.g x).det ≠ 0 :=
    fun x hx => ne_of_lt (S.vacuum.lorentzian x hx).det_neg
  let φ : ℝ → ℝ := fun s => f (γ s)
  let dφ : ℝ → ℝ := fun s => dirDeriv4 f (γ s) (v s)
  let ddφ : ℝ → ℝ := fun s =>
    (∑ μ : Fin 4, ∑ ν : Fin 4, pderiv4 μ (pderiv4 ν f) (γ s) * v s μ * v s ν) +
    (∑ σ : Fin 4, euclidGeodAccelVec4 S.g (γ s) (v s) σ * pderiv4 σ f (γ s))
  have hγ_UV : ∀ s ∈ Icc a b, γ s ∈ stationaryCylinder4 V := hγ_V
  have hγ_UΩ : ∀ s ∈ Icc a b, γ s ∈ stationaryCylinder4 S.Ω₃ :=
    fun s hs => S.Q_sub_Ω₃ (hV_sub_Q (hγ_V s hs))
  have hφ_hd : ∀ s ∈ Icc a b, HasDerivAt φ (dφ s) s := by
    intro s hs
    have hfd : DifferentiableAt ℝ f (γ s) :=
      ((hf_cd.contDiffAt (hUV_open.mem_nhds (hγ_UV s hs))).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hfd (hgeo.deriv_pos s hs)
  have hpf_cd : ∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 ν f) (stationaryCylinder4 V) :=
    fun ν => contDiffOn_pderiv4_top ν hUV_open hf_cd
  have hppf_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (pderiv4 ν f)) (stationaryCylinder4 V) :=
    fun μ ν => contDiffOn_pderiv4_top μ hUV_open (hpf_cd ν)
  have hdφ_hd : ∀ s ∈ Icc a b, HasDerivAt dφ (ddφ s) s := by
    intro s hs
    dsimp only [dφ, dirDeriv4]
    have hsum : HasDerivAt (fun r => ∑ ν : Fin 4, v r ν * pderiv4 ν f (γ r))
        (∑ ν : Fin 4,
          (euclidGeodAccelVec4 S.g (γ s) (v s) ν * pderiv4 ν f (γ s) +
           v s ν * dirDeriv4 (pderiv4 ν f) (γ s) (v s))) s := by
      refine HasDerivAt.fun_sum fun ν _ => ?_
      have hp_d : DifferentiableAt ℝ (pderiv4 ν f) (γ s) :=
        (((hpf_cd ν).contDiffAt (hUV_open.mem_nhds (hγ_UV s hs))).of_le
          (by simp)).differentiableAt one_ne_zero
      exact (hgeo.deriv_vel s hs ν).fun_mul
        (hasDerivAt_comp_vec4 hp_d (hgeo.deriv_pos s hs))
    refine hsum.congr_deriv ?_
    dsimp only [ddφ, dirDeriv4]
    simp only [Fin.sum_univ_four]; ring
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    fun s hs => (hφ_hd s hs).continuousAt.continuousWithinAt
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hgeo.le_endpoints⟩ hφ_cont
  by_contra hnot
  push Not at hnot
  obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := hnot
  have hφ_s₀_lt : φ s₀ < δ := lt_of_le_of_lt (hs₀_min hs₁_mem) hs₁_lt
  have hs₀_ne_a : s₀ ≠ a := fun h => by subst h; linarith
  have hs₀_ne_b : s₀ ≠ b := fun h => by subst h; linarith
  have hs₀_Ioo : s₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hs₀_mem.1 hs₀_ne_a.symm, lt_of_le_of_ne hs₀_mem.2 hs₀_ne_b⟩
  have hddφ_cont : ContinuousAt ddφ s₀ := by
    have hγ_c : ContinuousAt γ s₀ :=
      continuousAt_pi.mpr fun μ => (hgeo.deriv_pos s₀ hs₀_mem μ).continuousAt
    have hv_c : ∀ μ : Fin 4, ContinuousAt (fun s => v s μ) s₀ :=
      fun μ => (hgeo.deriv_vel s₀ hs₀_mem μ).continuousAt
    have hpf_c : ∀ σ : Fin 4, ContinuousAt (fun s => pderiv4 σ f (γ s)) s₀ :=
      fun σ => (((hpf_cd σ).contDiffAt (hUV_open.mem_nhds (hγ_UV s₀ hs₀_mem))).continuousAt).comp hγ_c
    have hppf_c : ∀ μ ν : Fin 4, ContinuousAt (fun s => pderiv4 μ (pderiv4 ν f) (γ s)) s₀ :=
      fun μ ν => (((hppf_cd μ ν).contDiffAt
        (hUV_open.mem_nhds (hγ_UV s₀ hs₀_mem))).continuousAt).comp hγ_c
    have hchr_c : ∀ σ μ ν : Fin 4, ContinuousAt (fun s => christoffel4 S.g (γ s) σ μ ν) s₀ :=
      fun σ μ ν => (((contDiffOn_christoffel4 hUΩ_open S.vacuum.smooth hdet σ μ ν).contDiffAt
        (hUΩ_open.mem_nhds (hγ_UΩ s₀ hs₀_mem))).continuousAt).comp hγ_c
    have hscale_c : ContinuousAt (fun s => euclidGeodScale4 S.g (γ s) (v s)) s₀ := by
      rw [ContinuousAt]; dsimp only [euclidGeodScale4]
      exact tendsto_finsetSum univ fun σ _ => tendsto_finsetSum univ fun μ _ =>
        tendsto_finsetSum univ fun ν _ =>
          ((((hv_c σ).mul (hchr_c σ μ ν)).mul (hv_c μ)).mul (hv_c ν)).tendsto
    have hacc_c : ∀ σ : Fin 4,
        ContinuousAt (fun s => euclidGeodAccelVec4 S.g (γ s) (v s) σ) s₀ := by
      intro σ; rw [ContinuousAt]; dsimp only [euclidGeodAccelVec4]
      exact (hscale_c.mul (hv_c σ)).tendsto.sub
        (tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ =>
          (((hchr_c σ μ ν).mul (hv_c μ)).mul (hv_c ν)).tendsto)
    rw [ContinuousAt]; dsimp only [ddφ]
    exact (tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ =>
      (((hppf_c μ ν).mul (hv_c μ)).mul (hv_c ν)).tendsto).add
      (tendsto_finsetSum univ fun σ _ => ((hacc_c σ).mul (hpf_c σ)).tendsto)
  obtain ⟨hdφ0, hddφ_nn⟩ :=
    deriv2_nonneg_of_interior_min hs₀_Ioo (fun s hs => hs₀_min hs) hφ_hd hdφ_hd hddφ_cont
  -- Compare `ddφ s₀` with `covHessian4 S.g (fun y => f y - f (γ s₀)) (γ s₀) (v s₀) (v s₀) < 0`
  let f₀ : Vec4 → ℝ := fun y => f y - f (γ s₀)
  have hpf₀ : ∀ y ∈ stationaryCylinder4 V, ∀ σ : Fin 4, pderiv4 σ f₀ y = pderiv4 σ f y := by
    intro y hy σ; dsimp only [f₀]
    have hd : DifferentiableAt ℝ f y :=
      ((hf_cd.contDiffAt (hUV_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_sub hd (differentiableAt_const _) σ, pderiv4_const, sub_zero]
  have hppf₀ : ∀ μ ν : Fin 4, pderiv4 μ (pderiv4 ν f₀) (γ s₀) = pderiv4 μ (pderiv4 ν f) (γ s₀) := by
    intro μ ν
    have hev : pderiv4 ν f₀ =ᶠ[𝓝 (γ s₀)] pderiv4 ν f := by
      filter_upwards [hUV_open.mem_nhds (hγ_UV s₀ hs₀_mem)] with y hy
      exact hpf₀ y hy ν
    exact pderiv4_eq_of_eventuallyEq hev μ
  have hpf₀_x₀ : ∀ σ : Fin 4, pderiv4 σ f₀ (γ s₀) = pderiv4 σ f (γ s₀) :=
    hpf₀ (γ s₀) (hγ_UV s₀ hs₀_mem)
  have hddφ_eq_hess :
      ddφ s₀ = covHessian4 S.g f₀ (γ s₀) (v s₀) (v s₀) := by
    dsimp only [ddφ, euclidGeodAccelVec4]
    unfold covHessian4
    simp_rw [hppf₀, hpf₀_x₀]
    have hdir0 : (∑ σ : Fin 4, v s₀ σ * pderiv4 σ f (γ s₀)) = 0 := hdφ0
    have hsplit :
        (∑ σ : Fin 4,
          (euclidGeodScale4 S.g (γ s₀) (v s₀) * v s₀ σ -
            ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 S.g (γ s₀) σ μ ν * v s₀ μ * v s₀ ν) *
          pderiv4 σ f (γ s₀)) =
        euclidGeodScale4 S.g (γ s₀) (v s₀) * (∑ σ : Fin 4, v s₀ σ * pderiv4 σ f (γ s₀)) -
        ∑ σ : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ s₀) σ μ ν * v s₀ μ * v s₀ ν) * pderiv4 σ f (γ s₀) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit, hdir0, mul_zero, zero_sub]
    simp only [Fin.sum_univ_four]; ring
  have hv_ne : v s₀ ≠ 0 := by
    intro h0
    have hu := hgeo.unit_speed s₀ hs₀_mem
    rw [h0] at hu; unfold euclidSq4 euclidSqFin at hu; simp at hu
  have hdir_f₀ : dirDeriv4 f₀ (γ s₀) (v s₀) = 0 := by
    unfold dirDeriv4; simp_rw [hpf₀_x₀]; exact hdφ0
  have hhess_neg : covHessian4 S.g f₀ (γ s₀) (v s₀) (v s₀) < 0 :=
    (hf_conv (γ s₀) (hγ_UV s₀ hs₀_mem)).2.2 (v s₀) hv_ne hdir_f₀
      (hgeo.null_vel s₀ hs₀_mem) (hgeo.orth_T s₀ hs₀_mem)
  linarith

/-- **Radu Lemma 4.1 (Part 1: Short `T`-Null Geodesic Convexity of `H_0`)**:
there exists `ε₀ > 0` such that `collarH0 S P` satisfies `IsShortTNullGeodConvex3 S ε₀ (collarH0 S P)`. -/
theorem exists_H0_short_T_null_geod_convex_scale
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) :
    ∃ ε₀ > 0, IsShortTNullGeodConvex3 S ε₀ (collarH0 S P) := by
  let A_ann : Set Vec3 := frontier P.C_plus ∩ S.closedErgoregion3
  have hA_sub_H0 : A_ann ⊆ collarH0 S P := by
    intro q ⟨hfr, hcl⟩
    refine ⟨hcl, ?_⟩
    rw [frontier_eq_closure_inter_closure,
      P.C_plus_open.isClosed_compl.closure_eq] at hfr
    exact hfr.2
  have hA_closed : IsClosed A_ann := by
    have h1 : A_ann = frontier P.C_plus ∩ collarH0 S P := by
      ext q; constructor
      · intro hq; exact ⟨hq.1, hA_sub_H0 hq⟩
      · intro hq; exact ⟨hq.1, hq.2.1⟩
    rw [h1]
    exact isClosed_frontier.inter P.H0_compact.isClosed
  have hA_cpt : IsCompact A_ann := P.H0_compact.of_isClosed_subset hA_closed hA_sub_H0
  have hA_sub_V : A_ann ⊆ P.V_ann := P.annulus_sub_V
  -- Uniform positive radius `ε₀ > 0` such that `ball q (2 * ε₀) ⊆ P.V_ann` for every `q ∈ A_ann`
  have hex_rad : ∃ ε₀ > 0, ∀ q ∈ A_ann, ball q (2 * ε₀) ⊆ P.V_ann := by
    have hloc : ∀ z : A_ann, ∃ r > 0, ball (z : Vec3) (2 * r) ⊆ P.V_ann := by
      intro z
      obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp P.V_ann_open z.1 (hA_sub_V z.2)
      exact ⟨r₀ / 2, half_pos hr₀, by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hsub⟩
    choose r_z hr_z hB_z using hloc
    obtain ⟨S_fin, hS_cov⟩ := hA_cpt.elim_finite_subcover
      (fun z : A_ann => ball (z : Vec3) (r_z z))
      (fun _ => isOpen_ball)
      (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hr_z ⟨q, hq⟩)⟩)
    let ε₀ : ℝ := S_fin.fold min 1 r_z / 2
    have hmin_pos : 0 < S_fin.fold min 1 r_z := by
      rw [Finset.lt_fold_min]; exact ⟨zero_lt_one, fun z _ => hr_z z⟩
    have hε₀_pos : 0 < ε₀ := half_pos hmin_pos
    have hε₀_le : ∀ z ∈ S_fin, 2 * ε₀ ≤ r_z z := by
      intro z hz
      have h1 : 2 * ε₀ = S_fin.fold min 1 r_z := by dsimp [ε₀]; ring
      rw [h1]
      by_contra hlt; push Not at hlt
      rw [Finset.lt_fold_min] at hlt
      exact lt_irrefl _ (hlt.2 z hz)
    refine ⟨ε₀, hε₀_pos, fun q hq y hy => ?_⟩
    obtain ⟨z₀, hz₀_S, hqz₀⟩ := mem_iUnion₂.mp (hS_cov hq)
    apply hB_z z₀
    rw [mem_ball] at hy hqz₀ ⊢
    have hle := hε₀_le z₀ hz₀_S
    linarith [dist_triangle y q z₀.1]
  obtain ⟨ε₀, hε₀_pos, hball_V⟩ := hex_rad
  refine ⟨ε₀, hε₀_pos, ?_⟩
  intro a b γ v hgeo hlen ha_H0 hb_H0 s hs
  have hs_erg := hgeo.mem_closedErgoregion3 hs
  by_contra hs_not_H0
  have hs_Cplus : spatialProj4 (γ s) ∈ P.C_plus := by
    by_contra hnot_C
    exact hs_not_H0 ⟨hs_erg, hnot_C⟩
  -- Connectedness of `[a, s]` forces `spatialProj4 (γ s_A) ∈ frontier P.C_plus` for some `s_A ∈ [a, s]`
  let πγ : ℝ → Vec3 := fun t => spatialProj4 (γ t)
  have hπγ_cont : ContinuousOn πγ (Icc a s) :=
    hgeo.continuousOn_spatialProj.mono (fun t ht => ⟨ht.1, ht.2.trans hs.2⟩)
  have hex_fr : ∃ s_A ∈ Icc a s, πγ s_A ∈ frontier P.C_plus := by
    by_contra hno_fr
    push Not at hno_fr
    let U₁ : Set Vec3 := P.C_plus
    let U₂ : Set Vec3 := (closure P.C_plus)ᶜ
    have hcov : πγ '' Icc a s ⊆ U₁ ∪ U₂ := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hcl : πγ t ∈ closure P.C_plus
      · left
        by_contra hnot_in
        have hfr : πγ t ∈ frontier P.C_plus := by
          rw [frontier_eq_closure_inter_closure, P.C_plus_open.isClosed_compl.closure_eq]
          exact ⟨hcl, hnot_in⟩
        exact hno_fr t ht hfr
      · exact Or.inr hcl
    have hconn : IsPreconnected (πγ '' Icc a s) :=
      (isPreconnected_Icc).image πγ hπγ_cont
    have ha_U₂ : πγ a ∈ (πγ '' Icc a s) ∩ U₂ := by
      refine ⟨⟨a, ⟨le_rfl, hs.1⟩, rfl⟩, ?_⟩
      intro hcl
      have hfr : πγ a ∈ frontier P.C_plus := by
        rw [frontier_eq_closure_inter_closure, P.C_plus_open.isClosed_compl.closure_eq]
        exact ⟨hcl, ha_H0.2⟩
      exact hno_fr a ⟨le_rfl, hs.1⟩ hfr
    have hs_U₁ : πγ s ∈ (πγ '' Icc a s) ∩ U₁ :=
      ⟨⟨s, ⟨hs.1, le_rfl⟩, rfl⟩, hs_Cplus⟩
    obtain ⟨w, _, hw₁, hw₂⟩ :=
      hconn U₁ U₂ P.C_plus_open isClosed_closure.isOpen_compl hcov
        ⟨πγ s, hs_U₁⟩ ⟨πγ a, ha_U₂⟩
    exact hw₂ (subset_closure hw₁)
  obtain ⟨s_A, hs_A, hfr_A⟩ := hex_fr
  have hs_A_ab : s_A ∈ Icc a b := ⟨hs_A.1, hs_A.2.trans hs.2⟩
  have hqA_ann : πγ s_A ∈ A_ann := ⟨hfr_A, hgeo.mem_closedErgoregion3 hs_A_ab⟩
  have hγ_in_V : ∀ t ∈ Icc a b, spatialProj4 (γ t) ∈ P.V_ann := by
    intro t ht
    apply hball_V (πγ s_A) hqA_ann
    rw [mem_ball]
    have hd := hgeo.dist_spatialProj_le ht hs_A_ab
    have habs : |t - s_A| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs_A_ab.1, hs_A_ab.2]
    linarith
  have ha_ge : P.δ_plus ≤ P.σ (γ a) := by
    by_contra hlt; push Not at hlt
    exact ha_H0.2 ((P.σ_lt_iff_mem_C_plus (γ a)
      (hγ_in_V a ⟨le_rfl, hgeo.le_endpoints⟩)).mp hlt)
  have hb_ge : P.δ_plus ≤ P.σ (γ b) := by
    by_contra hlt; push Not at hlt
    exact hb_H0.2 ((P.σ_lt_iff_mem_C_plus (γ b)
      (hγ_in_V b ⟨hgeo.le_endpoints, le_rfl⟩)).mp hlt)
  have hs_ge := superlevel_of_strict_T_null_convex_along_geod4 S P.V_ann_open P.V_ann_sub_Q
    P.σ_smooth P.σ_strict_T_null_convex hgeo hγ_in_V ha_ge hb_ge s hs
  have hs_lt : P.σ (γ s) < P.δ_plus :=
    (P.σ_lt_iff_mem_C_plus (γ s) (hγ_in_V s hs)).mpr hs_Cplus
  linarith

/-- **Radu Lemma 4.1 (Part 2: Arbitrary Intersections)**:
any intersection of sets satisfying `IsShortTNullGeodConvex3 S ε₀` again satisfies it. -/
lemma isShortTNullGeodConvex3_sInter
    (S : RotatingDegenerateVacuumExterior4) (ε₀ : ℝ)
    (𝒜 : Set (Set Vec3))
    (h𝒜 : ∀ K ∈ 𝒜, IsShortTNullGeodConvex3 S ε₀ K) :
    IsShortTNullGeodConvex3 S ε₀ (⋂₀ 𝒜) := by
  intro a b γ v hgeo hlen ha hb s hs
  rw [mem_sInter] at ha hb ⊢
  intro K hK
  exact h𝒜 K hK hgeo hlen (ha K hK) (hb K hK) s hs

/-- **Radu Lemma 4.1 (Part 3: Relative Excision `H \ (V \ C)`)**:
if `H` is compact and satisfies `IsShortTNullGeodConvex3 S ε₀ H`, `V ⊆ S.Q` is open, `C ⊆ V` is
relatively closed in `V` (`∃ F_cl, IsClosed F_cl ∧ C = V ∩ F_cl`), every short segment in `ℝ × V`
with endpoints in `C` remains in `C`, and `closure (H ∩ (V \ C)) ⊆ V`, then the compact set
`H' = H \ (V \ C)` satisfies `IsShortTNullGeodConvex3 S ε₀ H'`. -/
lemma isShortTNullGeodConvex3_sdiff_relClosed
    (S : RotatingDegenerateVacuumExterior4) {ε₀ : ℝ}
    {H V C : Set Vec3}
    (hH_conv : IsShortTNullGeodConvex3 S ε₀ H)
    (hV_open : IsOpen V)
    {F_cl : Set Vec3} (hF_closed : IsClosed F_cl) (hC_eq : C = V ∩ F_cl)
    (hC_conv : ∀ {a₀ b₀ : ℝ} {γ v : ℝ → Vec4},
      IsEuclidUnitTOrthNullGeodOn4 S a₀ b₀ γ v →
      b₀ - a₀ < ε₀ →
      (∀ s ∈ Icc a₀ b₀, spatialProj4 (γ s) ∈ V) →
      spatialProj4 (γ a₀) ∈ C →
      spatialProj4 (γ b₀) ∈ C →
      ∀ s ∈ Icc a₀ b₀, spatialProj4 (γ s) ∈ C)
    (h_cl_sub_V : closure (H ∩ (V \ C)) ⊆ V) :
    IsShortTNullGeodConvex3 S ε₀ (H \ (V \ C)) := by
  have hVC_open : IsOpen (V \ C) := by
    have hrw : V \ C = V ∩ F_clᶜ := by
      rw [hC_eq]; ext q; simp
    rw [hrw]
    exact hV_open.inter hF_closed.isOpen_compl
  intro a b γ v hgeo hlen ha' hb' s₀ hs₀
  have h_in_H : ∀ s ∈ Icc a b, spatialProj4 (γ s) ∈ H :=
    hH_conv hgeo hlen ha'.1 hb'.1
  refine ⟨h_in_H s₀ hs₀, ?_⟩
  intro hs₀_VC
  let πγ : ℝ → Vec3 := fun t => spatialProj4 (γ t)
  have hπγ_cont : ContinuousOn πγ (Icc a b) := hgeo.continuousOn_spatialProj
  -- Connected component `[a₀, b₀]` around `s₀` where `πγ ∈ V \ C`: take exit times left and right
  let L_set : Set ℝ := {t ∈ Icc a s₀ | πγ t ∉ V \ C}
  let R_set : Set ℝ := {t ∈ Icc s₀ b | πγ t ∉ V \ C}
  have ha_L : a ∈ L_set := ⟨⟨le_rfl, hs₀.1⟩, ha'.2⟩
  have hb_R : b ∈ R_set := ⟨⟨hs₀.2, le_rfl⟩, hb'.2⟩
  have hL_bdd : BddAbove L_set := ⟨s₀, fun _ ht => ht.1.2⟩
  have hR_bdd : BddBelow R_set := ⟨s₀, fun _ ht => ht.1.1⟩
  let a₀ : ℝ := sSup L_set
  let b₀ : ℝ := sInf R_set
  have ha_le_a₀ : a ≤ a₀ := le_csSup hL_bdd ha_L
  have ha₀_le_s₀ : a₀ ≤ s₀ := csSup_le ⟨a, ha_L⟩ fun _ ht => ht.1.2
  have hs₀_le_b₀ : s₀ ≤ b₀ := le_csInf ⟨b, hb_R⟩ fun _ ht => ht.1.1
  have hb₀_le_b : b₀ ≤ b := csInf_le hR_bdd hb_R
  have ha₀_ab : a₀ ∈ Icc a b := ⟨ha_le_a₀, ha₀_le_s₀.trans hs₀.2⟩
  have hb₀_ab : b₀ ∈ Icc a b := ⟨hs₀.1.trans hs₀_le_b₀, hb₀_le_b⟩
  -- Because `V \ C` is open and `πγ` is continuous on `[a, b]`, `πγ a₀ ∉ V \ C` and `πγ b₀ ∉ V \ C`
  have ha₀_not_VC : πγ a₀ ∉ V \ C := by
    intro ha₀_in
    obtain ⟨r_VC, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVC_open (πγ a₀) ha₀_in
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.continuousWithinAt_iff.mp (hπγ_cont a₀ ha₀_ab) r_VC hr_pos
    have ha_lt_a₀ : a < a₀ :=
      lt_of_le_of_ne ha_le_a₀ (fun heq => ha'.2 (heq ▸ ha₀_in))
    let ε₁ : ℝ := min (δ / 2) ((a₀ - a) / 2)
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ha_lt_a₀))
    obtain ⟨t, htL, hta₀⟩ := (lt_csSup_iff hL_bdd ⟨a, ha_L⟩).mp (sub_lt_self a₀ hε₁_pos)
    have ht_ab : t ∈ Icc a b := ⟨htL.1.1, htL.1.2.trans hs₀.2⟩
    have hdt : dist t a₀ < δ := by
      have hle : t ≤ a₀ := le_csSup hL_bdd htL
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      have h1 : ε₁ ≤ δ / 2 := min_le_left _ _
      linarith
    exact htL.2 (hr_sub (hδ_sub ht_ab hdt))
  have hb₀_not_VC : πγ b₀ ∉ V \ C := by
    intro hb₀_in
    obtain ⟨r_VC, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVC_open (πγ b₀) hb₀_in
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.continuousWithinAt_iff.mp (hπγ_cont b₀ hb₀_ab) r_VC hr_pos
    have hb₀_lt_b : b₀ < b :=
      lt_of_le_of_ne hb₀_le_b (fun heq => hb'.2 (heq ▸ hb₀_in))
    let ε₁ : ℝ := min (δ / 2) ((b - b₀) / 2)
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hb₀_lt_b))
    obtain ⟨t, htR, htb₀⟩ := (csInf_lt_iff hR_bdd ⟨b, hb_R⟩).mp (lt_add_of_pos_right b₀ hε₁_pos)
    have ht_ab : t ∈ Icc a b := ⟨hs₀.1.trans htR.1.1, htR.1.2⟩
    have hdt : dist t b₀ < δ := by
      have hge : b₀ ≤ t := csInf_le hR_bdd htR
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have h1 : ε₁ ≤ δ / 2 := min_le_left _ _
      linarith
    exact htR.2 (hr_sub (hδ_sub ht_ab hdt))
  have ha₀_lt_s₀ : a₀ < s₀ :=
    lt_of_le_of_ne ha₀_le_s₀ (fun h => ha₀_not_VC (h.symm ▸ hs₀_VC))
  have hs₀_lt_b₀ : s₀ < b₀ :=
    lt_of_le_of_ne hs₀_le_b₀ (fun h => hb₀_not_VC (h ▸ hs₀_VC))
  -- Every `t ∈ Ioo a₀ b₀` satisfies `πγ t ∈ H ∩ (V \ C)`
  have hIoo_in : ∀ t ∈ Ioo a₀ b₀, πγ t ∈ H ∩ (V \ C) := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨ha_le_a₀.trans (le_of_lt ht.1), (le_of_lt ht.2).trans hb₀_le_b⟩
    refine ⟨h_in_H t ht_ab, ?_⟩
    by_contra hnot_VC
    rcases le_total t s₀ with hts | hst
    · have htL : t ∈ L_set := ⟨⟨ht_ab.1, hts⟩, hnot_VC⟩
      exact not_le_of_gt ht.1 (le_csSup hL_bdd htL)
    · have htR : t ∈ R_set := ⟨⟨hst, ht_ab.2⟩, hnot_VC⟩
      exact not_le_of_gt ht.2 (csInf_le hR_bdd htR)
  -- Hence `πγ([a₀, b₀]) ⊆ closure (H ∩ (V \ C)) ⊆ V`, and `πγ a₀, πγ b₀ ∈ C`
  have hIcc_cl : ∀ t ∈ Icc a₀ b₀, πγ t ∈ closure (H ∩ (V \ C)) := by
    intro t ht
    have ht_ab : t ∈ Icc a b := ⟨ha_le_a₀.trans ht.1, ht.2.trans hb₀_le_b⟩
    rcases eq_or_lt_of_le ht.1 with heq_a | hgt
    · rw [← heq_a] at ht_ab ⊢
      rw [_root_.mem_closure_iff]
      intro U hU ha₀_U
      obtain ⟨r_U, hr_U, hr_sub⟩ := Metric.isOpen_iff.mp hU (πγ a₀) ha₀_U
      obtain ⟨δ, hδ, hδ_sub⟩ :=
        Metric.continuousWithinAt_iff.mp (hπγ_cont a₀ ht_ab) r_U hr_U
      let t₁ : ℝ := a₀ + min (δ / 2) ((s₀ - a₀) / 2)
      have ht₁_Ioo : t₁ ∈ Ioo a₀ b₀ := by
        dsimp [t₁]
        have hm : 0 < min (δ / 2) ((s₀ - a₀) / 2) :=
          lt_min (half_pos hδ) (half_pos (sub_pos.mpr ha₀_lt_s₀))
        have hle : min (δ / 2) ((s₀ - a₀) / 2) ≤ (s₀ - a₀) / 2 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      have ht₁_ab : t₁ ∈ Icc a b :=
        ⟨ha_le_a₀.trans (le_of_lt ht₁_Ioo.1), (le_of_lt ht₁_Ioo.2).trans hb₀_le_b⟩
      have hdt₁ : dist t₁ a₀ < δ := by
        dsimp [t₁]
        have hm : 0 < min (δ / 2) ((s₀ - a₀) / 2) :=
          lt_min (half_pos hδ) (half_pos (sub_pos.mpr ha₀_lt_s₀))
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      exact ⟨πγ t₁, hr_sub (hδ_sub ht₁_ab hdt₁), hIoo_in t₁ ht₁_Ioo⟩
    · rcases eq_or_lt_of_le ht.2 with heq_b | hlt
      · rw [heq_b] at ht_ab ⊢
        rw [_root_.mem_closure_iff]
        intro U hU hb₀_U
        obtain ⟨r_U, hr_U, hr_sub⟩ := Metric.isOpen_iff.mp hU (πγ b₀) hb₀_U
        obtain ⟨δ, hδ, hδ_sub⟩ :=
          Metric.continuousWithinAt_iff.mp (hπγ_cont b₀ ht_ab) r_U hr_U
        let t₁ : ℝ := b₀ - min (δ / 2) ((b₀ - s₀) / 2)
        have ht₁_Ioo : t₁ ∈ Ioo a₀ b₀ := by
          dsimp [t₁]
          have hm : 0 < min (δ / 2) ((b₀ - s₀) / 2) :=
            lt_min (half_pos hδ) (half_pos (sub_pos.mpr hs₀_lt_b₀))
          have hle : min (δ / 2) ((b₀ - s₀) / 2) ≤ (b₀ - s₀) / 2 := min_le_right _ _
          exact ⟨by linarith, by linarith⟩
        have ht₁_ab : t₁ ∈ Icc a b :=
          ⟨ha_le_a₀.trans (le_of_lt ht₁_Ioo.1), (le_of_lt ht₁_Ioo.2).trans hb₀_le_b⟩
        have hdt₁ : dist t₁ b₀ < δ := by
          dsimp [t₁]
          have hm : 0 < min (δ / 2) ((b₀ - s₀) / 2) :=
            lt_min (half_pos hδ) (half_pos (sub_pos.mpr hs₀_lt_b₀))
          rw [Real.dist_eq]
          have hdiff : b₀ - min (δ / 2) ((b₀ - s₀) / 2) - b₀ = -min (δ / 2) ((b₀ - s₀) / 2) := by ring
          rw [hdiff, abs_neg, abs_of_pos hm]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        exact ⟨πγ t₁, hr_sub (hδ_sub ht₁_ab hdt₁), hIoo_in t₁ ht₁_Ioo⟩
      · exact subset_closure (hIoo_in t ⟨hgt, hlt⟩)
  have hIcc_V : ∀ t ∈ Icc a₀ b₀, πγ t ∈ V :=
    fun t ht => h_cl_sub_V (hIcc_cl t ht)
  have ha₀_C : πγ a₀ ∈ C := by
    have hV := hIcc_V a₀ ⟨le_rfl, le_of_lt (ha₀_lt_s₀.trans hs₀_lt_b₀)⟩
    by_contra hnot_C
    exact ha₀_not_VC ⟨hV, hnot_C⟩
  have hb₀_C : πγ b₀ ∈ C := by
    have hV := hIcc_V b₀ ⟨le_of_lt (ha₀_lt_s₀.trans hs₀_lt_b₀), le_rfl⟩
    by_contra hnot_C
    exact hb₀_not_VC ⟨hV, hnot_C⟩
  have hgeo₀ : IsEuclidUnitTOrthNullGeodOn4 S a₀ b₀ γ v :=
    hgeo.mono ha_le_a₀ (le_of_lt (ha₀_lt_s₀.trans hs₀_lt_b₀)) hb₀_le_b
  have hlen₀ : b₀ - a₀ < ε₀ := by linarith [ha_le_a₀, hb₀_le_b, hlen]
  have hs₀_C : πγ s₀ ∈ C :=
    hC_conv hgeo₀ hlen₀ hIcc_V ha₀_C hb₀_C s₀ ⟨le_of_lt ha₀_lt_s₀, le_of_lt hs₀_lt_b₀⟩
  exact hs₀_VC.2 hs₀_C

/-- Spatial extension domain `W_H = P.C_plus ∪ ((D_0 \ H) ∩ S.openErgoregion3)` associated to a
compact obstruction set `H ⊆ H_0` (Radu `(4.9)`). -/
def extDomain3 (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) (H : Set Vec3) : Set Vec3 :=
  P.C_plus ∪ ((collarD0 S P \ H) ∩ S.openErgoregion3)

lemma isOpen_extDomain3 (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) {H : Set Vec3} (hH_cpt : IsCompact H) :
    IsOpen (extDomain3 S P H) := by
  have hrw : extDomain3 S P H = P.C_plus ∪ ((S.openErgoregion3 \ closure P.C_minus) \ H) := by
    ext q
    constructor
    · rintro (hCp | ⟨⟨⟨hq_cl, _⟩, hnotH⟩, hq_op⟩)
      · exact Or.inl hCp
      · by_cases hcl_Cm : q ∈ closure P.C_minus
        · exact Or.inl (P.closure_C_minus_sub ⟨hcl_Cm, hq_op.1⟩)
        · exact Or.inr ⟨⟨hq_op, hcl_Cm⟩, hnotH⟩
    · rintro (hCp | ⟨⟨hq_op, hnot_cl⟩, hnotH⟩)
      · exact Or.inl hCp
      · exact Or.inr ⟨⟨⟨⟨hq_op.1, le_of_lt hq_op.2⟩, fun hCm => hnot_cl (subset_closure hCm)⟩,
          hnotH⟩, hq_op⟩
  rw [hrw]
  exact P.C_plus_open.union
    ((S.isOpen_openErgoregion3.sdiff isClosed_closure).sdiff hH_cpt.isClosed)

lemma extDomain3_subset_Q (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) (H : Set Vec3) :
    extDomain3 S P H ⊆ S.Q := by
  rintro q (hC | ⟨_, hpos⟩)
  · exact P.C_plus_sub_Q hC
  · exact hpos.1

lemma extDomain3_collarH0_eq_C_plus (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) :
    extDomain3 S P (collarH0 S P) = P.C_plus := by
  ext q
  simp only [extDomain3, collarD0, collarH0, mem_union, mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro (hC | ⟨⟨⟨hq_cl, _⟩, hnot_H0⟩, _⟩)
    · exact hC
    · by_contra hnot_Cp
      exact hnot_H0 ⟨hq_cl, hnot_Cp⟩
  · intro hC; exact Or.inl hC

/-- Membership predicate `(H, Z, Φ) ∈ ℱ` for Radu's rotational extension family (§4.1, `(a)–(c)`). -/
structure IsMaximalFamilyExt4
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    (ε₀ : ℝ) (H : Set Vec3) (Z : VecField4) (Φ : ℝ → Vec4 → Vec4) : Prop where
  H_compact : IsCompact H
  H_sub_H0 : H ⊆ collarH0 S P
  ergosurface_H0_sub_H : collarH0 S P ∩ S.ergosurface3 ⊆ H
  H_short_null_convex : IsShortTNullGeodConvex3 S ε₀ H
  W_H_connected : IsConnected (extDomain3 S P H)
  periodic_flow : IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 (extDomain3 S P H))
  agrees_on_C_plus : ∀ x ∈ stationaryCylinder4 P.C_plus, Z x = S.Z_col x

lemma IsMaximalFamilyExt4.toAdmissible
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ) :
    IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H) Z Φ where
  W_open := isOpen_extDomain3 S P hfam.H_compact
  W_connected := hfam.W_H_connected
  W_sub_Q := extDomain3_subset_Q S P H
  C_plus_sub_W := subset_union_left
  periodic_flow := hfam.periodic_flow
  agrees_on_C_plus := hfam.agrees_on_C_plus

private structure NormedFamilyTriple4
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) (ε₀ : ℝ) where
  H : Set Vec3
  Z : VecField4
  Φ : ℝ → Vec4 → Vec4
  fam : IsMaximalFamilyExt4 S P ε₀ H Z Φ
  Z_zero_compl : ∀ x, x ∉ stationaryCylinder4 (extDomain3 S P H) → Z x = 0
  Φ_id_compl : ∀ θ x, x ∉ stationaryCylinder4 (extDomain3 S P H) → Φ θ x = x

private def normFamilyTripleOf
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ) :
    NormedFamilyTriple4 S P ε₀ := by
  classical
  let U : Set Vec4 := stationaryCylinder4 (extDomain3 S P H)
  have hU_open : IsOpen U := isOpen_stationaryCylinder4 (isOpen_extDomain3 S P hfam.H_compact)
  let Z' : VecField4 := fun x => if x ∈ U then Z x else 0
  let Φ' : ℝ → Vec4 → Vec4 := fun θ x => if x ∈ U then Φ θ x else x
  have hZ'_eq : ∀ x ∈ U, Z' x = Z x := fun x hx => by dsimp [Z']; simp [hx]
  have hΦ'_eq : ∀ θ : ℝ, ∀ x ∈ U, Φ' θ x = Φ θ x := fun _ x hx => by dsimp [Φ']; simp [hx]
  have hZ'_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z' x μ) U := by
    intro μ
    exact (hfam.periodic_flow.killing.smooth μ).congr fun x hx => by rw [hZ'_eq x hx]
  have hZ'_kill : IsKillingField4 Z' S.g U :=
    ⟨hZ'_cd, fun x hx a b => by
      have hev : ∀ ρ : Fin 4, (fun y => Z' y ρ) =ᶠ[𝓝 x] (fun y => Z y ρ) := fun ρ => by
        filter_upwards [hU_open.mem_nhds hx] with y hy
        rw [hZ'_eq y hy]
      unfold lieDerivMetric4
      rw [hZ'_eq x hx]
      simp_rw [pderiv4_eq_of_eventuallyEq (hev _) a, pderiv4_eq_of_eventuallyEq (hev _) b]
      exact hfam.periodic_flow.killing.killing x hx a b⟩
  have hZ'_comm : ∀ x ∈ U, lieBracket4 stationaryVec4 Z' x = 0 := by
    intro x hx
    have hev : ∀ ρ : Fin 4, (fun y => Z' y ρ) =ᶠ[𝓝 x] (fun y => Z y ρ) := fun ρ => by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      rw [hZ'_eq y hy]
    ext σ; unfold lieBracket4
    rw [hZ'_eq x hx]
    simp_rw [pderiv4_eq_of_eventuallyEq (hev σ)]
    exact congr_fun (hfam.periodic_flow.commutes_stationary x hx) σ
  have hΦ'_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ' p.1 p.2 μ) (Set.univ ×ˢ U) := by
    intro μ
    exact (hfam.periodic_flow.flow_smooth μ).congr fun p hp => by rw [hΦ'_eq p.1 p.2 hp.2]
  have hstat_U : ∀ s : ℝ, ∀ x ∈ U, stationaryFlow4 s x ∈ U := by
    intro s x hx
    change spatialProj4 (stationaryFlow4 s x) ∈ extDomain3 S P H
    have : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
      ext i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    rw [this]; exact hx
  have hpflow' : IsEffectivePeriodicKillingFlow4 Z' Φ' S.g U :=
    { killing := hZ'_kill
      commutes_stationary := hZ'_comm
      flow_smooth := hΦ'_cd
      flow_maps := fun θ x hx => by rw [hΦ'_eq θ x hx]; exact hfam.periodic_flow.flow_maps θ x hx
      flow_zero := fun x hx => by rw [hΦ'_eq 0 x hx]; exact hfam.periodic_flow.flow_zero x hx
      flow_add := fun θ₁ θ₂ x hx => by
        rw [hΦ'_eq (θ₁ + θ₂) x hx, hΦ'_eq θ₂ x hx,
          hΦ'_eq θ₁ (Φ θ₂ x) (hfam.periodic_flow.flow_maps θ₂ x hx)]
        exact hfam.periodic_flow.flow_add θ₁ θ₂ x hx
      flow_stationary := fun θ s x hx => by
        rw [hΦ'_eq θ (stationaryFlow4 s x) (hstat_U s x hx), hΦ'_eq θ x hx]
        exact hfam.periodic_flow.flow_stationary θ s x hx
      flow_generator := fun x hx μ => by
        have hfn : (fun θ => Φ' θ x μ) = fun θ => Φ θ x μ := by ext θ; rw [hΦ'_eq θ x hx]
        rw [hfn, hZ'_eq x hx]; exact hfam.periodic_flow.flow_generator x hx μ
      flow_period := fun x hx => by
        rw [hΦ'_eq (2 * Real.pi) x hx]; exact hfam.periodic_flow.flow_period x hx
      effective_period := fun θ h0 h2pi => by
        obtain ⟨x, hxU, hne⟩ := hfam.periodic_flow.effective_period θ h0 h2pi
        exact ⟨x, hxU, by rw [hΦ'_eq θ x hxU]; exact hne⟩ }
  exact
    { H := H
      Z := Z'
      Φ := Φ'
      fam :=
        { H_compact := hfam.H_compact
          H_sub_H0 := hfam.H_sub_H0
          ergosurface_H0_sub_H := hfam.ergosurface_H0_sub_H
          H_short_null_convex := hfam.H_short_null_convex
          W_H_connected := hfam.W_H_connected
          periodic_flow := hpflow'
          agrees_on_C_plus := fun x hx => by
            have hxU : x ∈ U := Or.inl hx
            rw [hZ'_eq x hxU]; exact hfam.agrees_on_C_plus x hx }
      Z_zero_compl := fun x hx => by dsimp [Z', U]; simp [hx]
      Φ_id_compl := fun _ x hx => by dsimp [Φ', U]; simp [hx] }

private lemma normFamilyTripleOf_Z_eq
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 (extDomain3 S P H)) :
    (normFamilyTripleOf hfam).Z x = Z x := by
  dsimp [normFamilyTripleOf]
  simp [hx]

lemma extDomain3_mono {S : RotatingDegenerateVacuumExterior4}
    {P : DegenerateCollarConvexityPackage4 S} {H₁ H₂ : Set Vec3}
    (hsub : H₂ ⊆ H₁) :
    extDomain3 S P H₁ ⊆ extDomain3 S P H₂ := by
  rintro q (hC | ⟨⟨hD, hnot1⟩, hpos⟩)
  · exact Or.inl hC
  · exact Or.inr ⟨⟨hD, fun h2 => hnot1 (hsub h2)⟩, hpos⟩

private instance instPreorderNormedFamilyTriple4
    {S : RotatingDegenerateVacuumExterior4}
    {P : DegenerateCollarConvexityPackage4 S} {ε₀ : ℝ} :
    Preorder (NormedFamilyTriple4 S P ε₀) where
  le t₁ t₂ :=
    t₂.H ⊆ t₁.H ∧
    ∀ x ∈ stationaryCylinder4 (extDomain3 S P t₁.H), t₂.Z x = t₁.Z x
  le_refl _ := ⟨Subset.rfl, fun _ _ => rfl⟩
  le_trans t₁ t₂ t₃ h12 h23 :=
    ⟨h23.1.trans h12.1, fun x hx₁ =>
      (h23.2 x (extDomain3_mono (H₁ := t₁.H) (H₂ := t₂.H) h12.1 hx₁)).trans (h12.2 x hx₁)⟩

/-- **Zorn Maximal Rotational Extension Theorem** (Radu §4.1, `(4.9)–(4.11)`):
given `ε₀ > 0` from Lemma 4.1 (`IsShortTNullGeodConvex3 S ε₀ (collarH0 S P)`), there exists a
maximal element `(H, Z, Φ)` satisfying `IsMaximalFamilyExt4 S P ε₀ H Z Φ`, i.e., any
`(H', Z', Φ')` satisfying `IsMaximalFamilyExt4 S P ε₀ H' Z' Φ'` with `H' ⊆ H` and
`Z' = Z` on `stationaryCylinder4 (extDomain3 S P H)` satisfies `H' = H`. -/
theorem exists_maximal_ergoregion_extension4
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    {ε₀ : ℝ} (hH0_conv : IsShortTNullGeodConvex3 S ε₀ (collarH0 S P)) :
    ∃ (H : Set Vec3) (Z : VecField4) (Φ : ℝ → Vec4 → Vec4),
      IsMaximalFamilyExt4 S P ε₀ H Z Φ ∧
      ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
        IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
        H' ⊆ H →
        (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
        H' = H := by
  -- Base element `(H_0, S.Z_col, S.Φ_col)`
  have hbase_fam : IsMaximalFamilyExt4 S P ε₀ (collarH0 S P) S.Z_col S.Φ_col := by
    have hdom_eq := extDomain3_collarH0_eq_C_plus S P
    exact
      { H_compact := isCompact_collarH0 S P
        H_sub_H0 := Subset.rfl
        ergosurface_H0_sub_H := inter_subset_left
        H_short_null_convex := hH0_conv
        W_H_connected := by rw [hdom_eq]; exact P.C_plus_connected
        periodic_flow := by
          have hc : stationaryCylinder4 (extDomain3 S P (collarH0 S P)) =
              stationaryCylinder4 P.C_plus := by rw [hdom_eq]
          rw [hc]; exact P.periodic_C_plus_flow
        agrees_on_C_plus := fun _ _ => rfl }
  let t₀ : NormedFamilyTriple4 S P ε₀ := normFamilyTripleOf hbase_fam
  have hle_flow : ∀ {t₁ t₂ : NormedFamilyTriple4 S P ε₀},
      t₁ ≤ t₂ →
      ∀ x ∈ stationaryCylinder4 (extDomain3 S P t₁.H), ∀ θ : ℝ, t₂.Φ θ x = t₁.Φ θ x := by
    intro t₁ t₂ h12 x hx₁ θ
    have hU₁ : IsOpen (stationaryCylinder4 (extDomain3 S P t₁.H)) :=
      isOpen_stationaryCylinder4 (isOpen_extDomain3 S P t₁.fam.H_compact)
    have hU₂ : IsOpen (stationaryCylinder4 (extDomain3 S P t₂.H)) :=
      isOpen_stationaryCylinder4 (isOpen_extDomain3 S P t₂.fam.H_compact)
    have hsub₁₂ : stationaryCylinder4 (extDomain3 S P t₁.H) ⊆
        stationaryCylinder4 (extDomain3 S P t₂.H) :=
      fun _ hy => extDomain3_mono h12.1 hy
    have heq := periodic_killing_flow_eq_on_inter4 hU₂ hU₁
      t₂.fam.periodic_flow.toIsPeriodicKillingFlow4
      t₁.fam.periodic_flow.toIsPeriodicKillingFlow4
      (fun y hy => h12.2 y hy.2)
    exact (heq x ⟨hsub₁₂ hx₁, hx₁⟩ θ).1
  -- Every chain `c` in `(NormedFamilyTriple4 S P ε₀, ≤)` has an upper bound
  have hchain_ub : ∀ c : Set (NormedFamilyTriple4 S P ε₀),
      IsChain (· ≤ ·) c → ∃ ub, ∀ t ∈ c, t ≤ ub := by
    intro c hc
    by_cases hc_ne : c.Nonempty
    · obtain ⟨t_ref, ht_ref⟩ := hc_ne
      let H_C : Set Vec3 := ⋂ t ∈ c, t.H
      have hHC_sub_t : ∀ t ∈ c, H_C ⊆ t.H := fun t ht => biInter_subset_of_mem ht
      have hHC_sub_H0 : H_C ⊆ collarH0 S P :=
        (hHC_sub_t t_ref ht_ref).trans t_ref.fam.H_sub_H0
      have hHC_closed : IsClosed H_C :=
        isClosed_biInter fun t _ => t.fam.H_compact.isClosed
      have hHC_cpt : IsCompact H_C :=
        (isCompact_collarH0 S P).of_isClosed_subset hHC_closed hHC_sub_H0
      have hHC_ergo : collarH0 S P ∩ S.ergosurface3 ⊆ H_C :=
        subset_iInter₂ fun t _ => t.fam.ergosurface_H0_sub_H
      have hHC_conv : IsShortTNullGeodConvex3 S ε₀ H_C := by
        let 𝒜 : Set (Set Vec3) := (fun t : NormedFamilyTriple4 S P ε₀ => t.H) '' c
        have hrw : H_C = ⋂₀ 𝒜 := by ext q; simp [H_C, 𝒜]
        rw [hrw]
        intro a b γ v
        exact isShortTNullGeodConvex3_sInter S ε₀ 𝒜
          (by rintro K ⟨t, _, rfl⟩; exact t.fam.H_short_null_convex)
      have hdom_eq : extDomain3 S P H_C = ⋃ t ∈ c, extDomain3 S P t.H := by
        ext q
        constructor
        · rintro (hCp | ⟨⟨hD0, hnot_HC⟩, hpos⟩)
          · exact mem_iUnion₂.mpr ⟨t_ref, ht_ref, Or.inl hCp⟩
          · simp only [H_C, mem_iInter] at hnot_HC
            push Not at hnot_HC
            obtain ⟨t, ht_c, hq_not_t⟩ := hnot_HC
            exact mem_iUnion₂.mpr ⟨t, ht_c, Or.inr ⟨⟨hD0, hq_not_t⟩, hpos⟩⟩
        · intro hq
          obtain ⟨t, ht_c, hq_t⟩ := mem_iUnion₂.mp hq
          exact extDomain3_mono (hHC_sub_t t ht_c) hq_t
      have hWC_conn : IsConnected (extDomain3 S P H_C) := by
        obtain ⟨q_cp, hq_cp⟩ := P.C_plus_connected.nonempty
        refine ⟨⟨q_cp, Or.inl hq_cp⟩, fun U V hU hV hcov h1 h2 => ?_⟩
        obtain ⟨z₁, hz₁, hz₁U⟩ := h1
        obtain ⟨z₂, hz₂, hz₂V⟩ := h2
        rw [hdom_eq] at hz₁ hz₂
        obtain ⟨t₁, ht₁, hz₁_t₁⟩ := mem_iUnion₂.mp hz₁
        obtain ⟨t₂, ht₂, hz₂_t₂⟩ := mem_iUnion₂.mp hz₂
        have hq_UV : q_cp ∈ U ∪ V := hcov (Or.inl hq_cp)
        rcases hq_UV with hqU | hqV
        · obtain ⟨w, hw, hwUV⟩ := t₂.fam.W_H_connected.isPreconnected U V hU hV
            (fun y hy => hcov (by rw [hdom_eq]; exact mem_iUnion₂.mpr ⟨t₂, ht₂, hy⟩))
            ⟨q_cp, Or.inl hq_cp, hqU⟩ ⟨z₂, hz₂_t₂, hz₂V⟩
          exact ⟨w, by rw [hdom_eq]; exact mem_iUnion₂.mpr ⟨t₂, ht₂, hw⟩, hwUV⟩
        · obtain ⟨w, hw, hwUV⟩ := t₁.fam.W_H_connected.isPreconnected U V hU hV
            (fun y hy => hcov (by rw [hdom_eq]; exact mem_iUnion₂.mpr ⟨t₁, ht₁, hy⟩))
            ⟨z₁, hz₁_t₁, hz₁U⟩ ⟨q_cp, Or.inl hq_cp, hqV⟩
          exact ⟨w, by rw [hdom_eq]; exact mem_iUnion₂.mpr ⟨t₁, ht₁, hw⟩, hwUV⟩
      classical
      let U_t : NormedFamilyTriple4 S P ε₀ → Set Vec4 :=
        fun t => stationaryCylinder4 (extDomain3 S P t.H)
      let U_C : Set Vec4 := stationaryCylinder4 (extDomain3 S P H_C)
      have hUC_eq : U_C = ⋃ t ∈ c, U_t t := by
        ext x; change spatialProj4 x ∈ extDomain3 S P H_C ↔ _
        rw [hdom_eq]; simp [U_t, stationaryCylinder4]
      let Z_raw : VecField4 := fun x =>
        if h : ∃ t ∈ c, x ∈ U_t t then (Classical.choose h).Z x else 0
      let Φ_raw : ℝ → Vec4 → Vec4 := fun θ x =>
        if h : ∃ t ∈ c, x ∈ U_t t then (Classical.choose h).Φ θ x else x
      have hchain_agree : ∀ {t₁ t₂ : NormedFamilyTriple4 S P ε₀},
          t₁ ∈ c → t₂ ∈ c → ∀ {x : Vec4}, x ∈ U_t t₁ → x ∈ U_t t₂ →
          t₁.Z x = t₂.Z x ∧ ∀ θ : ℝ, t₁.Φ θ x = t₂.Φ θ x := by
        intro t₁ t₂ ht₁ ht₂ x hx₁ hx₂
        by_cases heq : t₁ = t₂
        · subst heq; exact ⟨rfl, fun _ => rfl⟩
        · rcases hc ht₁ ht₂ heq with h12 | h21
          · exact ⟨(h12.2 x hx₁).symm, fun θ => (hle_flow h12 x hx₁ θ).symm⟩
          · exact ⟨h21.2 x hx₂, fun θ => hle_flow h21 x hx₂ θ⟩
      have hZ_on_t : ∀ t ∈ c, ∀ x ∈ U_t t, Z_raw x = t.Z x := by
        intro t ht x hx
        have hex : ∃ t' ∈ c, x ∈ U_t t' := ⟨t, ht, hx⟩
        have hd : Z_raw x = (Classical.choose hex).Z x := by dsimp [Z_raw]; simp [hex]
        rw [hd]
        obtain ⟨ht', hx'⟩ := Classical.choose_spec hex
        exact (hchain_agree ht' ht hx' hx).1
      have hΦ_on_t : ∀ t ∈ c, ∀ θ : ℝ, ∀ x ∈ U_t t, Φ_raw θ x = t.Φ θ x := by
        intro t ht θ x hx
        have hex : ∃ t' ∈ c, x ∈ U_t t' := ⟨t, ht, hx⟩
        have hd : Φ_raw θ x = (Classical.choose hex).Φ θ x := by dsimp [Φ_raw]; simp [hex]
        rw [hd]
        obtain ⟨ht', hx'⟩ := Classical.choose_spec hex
        exact (hchain_agree ht' ht hx' hx).2 θ
      have hUt_open : ∀ t ∈ c, IsOpen (U_t t) :=
        fun t _ => isOpen_stationaryCylinder4 (isOpen_extDomain3 S P t.fam.H_compact)
      have hUt_sub : ∀ t ∈ c, U_t t ⊆ U_C := by
        intro t ht x hx; rw [hUC_eq]; exact mem_iUnion₂.mpr ⟨t, ht, hx⟩
      have hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_raw x μ) U_C := by
        intro μ x hx
        rw [hUC_eq] at hx
        obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
        have hev : (fun y => Z_raw y μ) =ᶠ[𝓝 x] (fun y => t.Z y μ) := by
          filter_upwards [(hUt_open t ht).mem_nhds hxt] with y hy
          rw [hZ_on_t t ht y hy]
        exact (((t.fam.periodic_flow.killing.smooth μ).contDiffAt
          ((hUt_open t ht).mem_nhds hxt)).congr_of_eventuallyEq hev).contDiffWithinAt
      have hZ_kill : IsKillingField4 Z_raw S.g U_C :=
        ⟨hZ_cd, fun x hx a b => by
          rw [hUC_eq] at hx
          obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
          have hev : ∀ ρ : Fin 4, (fun y => Z_raw y ρ) =ᶠ[𝓝 x] (fun y => t.Z y ρ) := fun ρ => by
            filter_upwards [(hUt_open t ht).mem_nhds hxt] with y hy
            rw [hZ_on_t t ht y hy]
          unfold lieDerivMetric4
          rw [hZ_on_t t ht x hxt]
          simp_rw [pderiv4_eq_of_eventuallyEq (hev _) a, pderiv4_eq_of_eventuallyEq (hev _) b]
          exact t.fam.periodic_flow.killing.killing x hxt a b⟩
      have hZ_comm : ∀ x ∈ U_C, lieBracket4 stationaryVec4 Z_raw x = 0 := by
        intro x hx
        rw [hUC_eq] at hx
        obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
        have hev : ∀ ρ : Fin 4, (fun y => Z_raw y ρ) =ᶠ[𝓝 x] (fun y => t.Z y ρ) := fun ρ => by
          filter_upwards [(hUt_open t ht).mem_nhds hxt] with y hy
          rw [hZ_on_t t ht y hy]
        ext σ; unfold lieBracket4
        rw [hZ_on_t t ht x hxt]
        simp_rw [pderiv4_eq_of_eventuallyEq (hev σ)]
        exact congr_fun (t.fam.periodic_flow.commutes_stationary x hxt) σ
      have hΦ_cd : ∀ μ : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ_raw p.1 p.2 μ) (Set.univ ×ˢ U_C) := by
        intro μ p hp
        have hx := hp.2
        rw [hUC_eq] at hx
        obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
        have hopen_p : IsOpen (Set.univ ×ˢ U_t t : Set (ℝ × Vec4)) :=
          isOpen_univ.prod (hUt_open t ht)
        have hev : (fun q : ℝ × Vec4 => Φ_raw q.1 q.2 μ) =ᶠ[𝓝 p]
            (fun q : ℝ × Vec4 => t.Φ q.1 q.2 μ) := by
          filter_upwards [hopen_p.mem_nhds ⟨trivial, hxt⟩] with q hq
          rw [hΦ_on_t t ht q.1 q.2 hq.2]
        exact (((t.fam.periodic_flow.flow_smooth μ).contDiffAt
          (hopen_p.mem_nhds ⟨trivial, hxt⟩)).congr_of_eventuallyEq hev).contDiffWithinAt
      have hpflow_C : IsEffectivePeriodicKillingFlow4 Z_raw Φ_raw S.g U_C :=
        { killing := hZ_kill
          commutes_stationary := hZ_comm
          flow_smooth := hΦ_cd
          flow_maps := fun θ x hx => by
            rw [hUC_eq] at hx; obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
            rw [hΦ_on_t t ht θ x hxt]
            exact hUt_sub t ht (t.fam.periodic_flow.flow_maps θ x hxt)
          flow_zero := fun x hx => by
            rw [hUC_eq] at hx; obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
            rw [hΦ_on_t t ht 0 x hxt]; exact t.fam.periodic_flow.flow_zero x hxt
          flow_add := fun θ₁ θ₂ x hx => by
            rw [hUC_eq] at hx; obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
            rw [hΦ_on_t t ht (θ₁ + θ₂) x hxt, hΦ_on_t t ht θ₂ x hxt,
              hΦ_on_t t ht θ₁ (t.Φ θ₂ x) (t.fam.periodic_flow.flow_maps θ₂ x hxt)]
            exact t.fam.periodic_flow.flow_add θ₁ θ₂ x hxt
          flow_stationary := fun θ s x hx => by
            rw [hUC_eq] at hx; obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
            have hs_t : stationaryFlow4 s x ∈ U_t t := by
              change spatialProj4 (stationaryFlow4 s x) ∈ extDomain3 S P t.H
              have : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
                ext i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
              rw [this]; exact hxt
            rw [hΦ_on_t t ht θ (stationaryFlow4 s x) hs_t, hΦ_on_t t ht θ x hxt]
            exact t.fam.periodic_flow.flow_stationary θ s x hxt
          flow_generator := fun x hx μ => by
            rw [hUC_eq] at hx; obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
            have hfn : (fun θ => Φ_raw θ x μ) = fun θ => t.Φ θ x μ := by
              ext θ; rw [hΦ_on_t t ht θ x hxt]
            rw [hfn, hZ_on_t t ht x hxt]
            exact t.fam.periodic_flow.flow_generator x hxt μ
          flow_period := fun x hx => by
            rw [hUC_eq] at hx; obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
            rw [hΦ_on_t t ht (2 * Real.pi) x hxt]
            exact t.fam.periodic_flow.flow_period x hxt
          effective_period := fun θ h0 h2pi => by
            obtain ⟨x, hxt, hne⟩ := t_ref.fam.periodic_flow.effective_period θ h0 h2pi
            exact ⟨x, hUt_sub t_ref ht_ref hxt, by rw [hΦ_on_t t_ref ht_ref θ x hxt]; exact hne⟩ }
      have hfam_C : IsMaximalFamilyExt4 S P ε₀ H_C Z_raw Φ_raw :=
        { H_compact := hHC_cpt
          H_sub_H0 := hHC_sub_H0
          ergosurface_H0_sub_H := hHC_ergo
          H_short_null_convex := hHC_conv
          W_H_connected := hWC_conn
          periodic_flow := hpflow_C
          agrees_on_C_plus := fun x hx => by
            rw [hZ_on_t t_ref ht_ref x (Or.inl hx)]
            exact t_ref.fam.agrees_on_C_plus x hx }
      let ub : NormedFamilyTriple4 S P ε₀ := normFamilyTripleOf hfam_C
      refine ⟨ub, fun t ht => ⟨hHC_sub_t t ht, fun x hxt => ?_⟩⟩
      have hx_UC : x ∈ U_C := hUt_sub t ht hxt
      rw [normFamilyTripleOf_Z_eq hfam_C hx_UC, hZ_on_t t ht x hxt]
    · refine ⟨t₀, fun t ht => False.elim (hc_ne ⟨t, ht⟩)⟩
  obtain ⟨m, hm_max⟩ := zorn_le₀ (Set.univ : Set (NormedFamilyTriple4 S P ε₀))
    fun c _ hc => let ⟨ub, hub⟩ := hchain_ub c hc; ⟨ub, trivial, hub⟩
  refine ⟨m.H, m.Z, m.Φ, m.fam, ?_⟩
  intro H' Z' Φ' hfam' hsub' hagree'
  let t' : NormedFamilyTriple4 S P ε₀ := normFamilyTripleOf hfam'
  have hle' : m ≤ t' := by
    refine ⟨hsub', fun x hxm => ?_⟩
    have hx' : x ∈ stationaryCylinder4 (extDomain3 S P H') := extDomain3_mono hsub' hxm
    rw [normFamilyTripleOf_Z_eq hfam' hx', hagree' x hxm]
  have hge' : t' ≤ m := hm_max.2 trivial hle'
  exact Subset.antisymm hsub' hge'.1

/-! ### 2A. Euclidean `L²` geometry, exterior normal cones, and positive local reach (Federer 1959) -/

/-- Standard Euclidean inner product `u · v = ∑_i u_i v_i` on `ℝ³`. -/
def euclidDot3 (u v : Vec3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Continuous linear functional `v ↦ euclidDot3 u v` on `ℝ³`. -/
def euclidDot3CLM (u : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, (u i) • coordCLM3 i

lemma euclidDot3CLM_apply (u v : Vec3) : euclidDot3CLM u v = euclidDot3 u v := by
  dsimp [euclidDot3CLM, euclidDot3]
  simp [coordCLM3]

lemma euclidDot3_comm (u v : Vec3) : euclidDot3 u v = euclidDot3 v u := by
  unfold euclidDot3; simp only [Fin.sum_univ_three]; ring

lemma euclidDot3_self (u : Vec3) : euclidDot3 u u = euclidSqFin 3 u := by
  unfold euclidDot3 euclidSqFin; simp only [Fin.sum_univ_three]; ring

lemma euclidSq3_sub (u v : Vec3) :
    euclidSqFin 3 (u - v) = euclidSqFin 3 u - 2 * euclidDot3 u v + euclidSqFin 3 v := by
  unfold euclidSqFin euclidDot3; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring

lemma euclidSq3_add (u v : Vec3) :
    euclidSqFin 3 (u + v) = euclidSqFin 3 u + 2 * euclidDot3 u v + euclidSqFin 3 v := by
  unfold euclidSqFin euclidDot3; simp only [Pi.add_apply, Fin.sum_univ_three]; ring

lemma euclidSq3_smul (c : ℝ) (u : Vec3) :
    euclidSqFin 3 (c • u) = c ^ 2 * euclidSqFin 3 u := by
  unfold euclidSqFin; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

lemma euclidDot3_cauchy_schwarz_sq (u v : Vec3) :
    (euclidDot3 u v) ^ 2 ≤ euclidSqFin 3 u * euclidSqFin 3 v := by
  have hlag :
      euclidSqFin 3 u * euclidSqFin 3 v - (euclidDot3 u v) ^ 2 =
        (u 0 * v 1 - u 1 * v 0) ^ 2 +
        (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 2 * v 0 - u 0 * v 2) ^ 2 := by
    unfold euclidSqFin euclidDot3
    simp only [Fin.sum_univ_three]; ring
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 2 * v 0 - u 0 * v 2)]

lemma abs_euclidDot3_le (u v : Vec3) :
    |euclidDot3 u v| ≤ Real.sqrt (euclidSqFin 3 u) * Real.sqrt (euclidSqFin 3 v) := by
  rw [← Real.sqrt_mul (euclidSqFin_nonneg 3 u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (euclidDot3_cauchy_schwarz_sq u v)

lemma euclidNorm3_eq_sqrt (u : Vec3) :
    euclidNorm3 u = Real.sqrt (euclidSqFin 3 u) := rfl

lemma sq_euclidNorm3' (u : Vec3) : (euclidNorm3 u) ^ 2 = euclidSqFin 3 u :=
  Real.sq_sqrt (euclidSqFin_nonneg 3 u)

lemma continuous_euclidSqFin3 : Continuous (euclidSqFin 3) := by
  unfold euclidSqFin
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

lemma continuous_euclidNorm3 : Continuous euclidNorm3 :=
  Real.continuous_sqrt.comp continuous_euclidSqFin3

lemma euclidNorm3_eq_zero_iff (u : Vec3) : euclidNorm3 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hsq : euclidSqFin 3 u = 0 := by
      have := sq_euclidNorm3' u; rw [h] at this; linarith
    ext i
    have hi : (u i) ^ 2 ≤ 0 := by
      rw [← hsq]
      exact Finset.single_le_sum (f := fun j : Fin 3 => (u j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  · rintro rfl
    unfold euclidNorm3 euclidNormSq3; simp

lemma euclidNorm3_neg (u : Vec3) : euclidNorm3 (-u) = euclidNorm3 u := by
  have : euclidSqFin 3 (-u) = euclidSqFin 3 u := by
    unfold euclidSqFin; simp
  rw [euclidNorm3_eq_sqrt, euclidNorm3_eq_sqrt, this]

lemma euclidNorm3_sub_comm (u v : Vec3) : euclidNorm3 (u - v) = euclidNorm3 (v - u) := by
  have : u - v = -(v - u) := by abel
  rw [this, euclidNorm3_neg]

lemma euclidNorm3_smul (c : ℝ) (u : Vec3) :
    euclidNorm3 (c • u) = |c| * euclidNorm3 u := by
  rw [euclidNorm3_eq_sqrt, euclidNorm3_eq_sqrt, euclidSq3_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma euclidNorm3_add_le (u v : Vec3) :
    euclidNorm3 (u + v) ≤ euclidNorm3 u + euclidNorm3 v := by
  have hcs := le_trans (le_abs_self _) (abs_euclidDot3_le u v)
  have hsq : (euclidNorm3 (u + v)) ^ 2 ≤ (euclidNorm3 u + euclidNorm3 v) ^ 2 := by
    rw [sq_euclidNorm3', euclidSq3_add]
    have h1 := sq_euclidNorm3' u
    have h2 := sq_euclidNorm3' v
    rw [← euclidNorm3_eq_sqrt, ← euclidNorm3_eq_sqrt] at hcs
    nlinarith
  have habs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (euclidNorm3_nonneg _),
    Real.sqrt_sq (add_nonneg (euclidNorm3_nonneg _) (euclidNorm3_nonneg _))] at habs

lemma euclidNorm3_triangle (x y z : Vec3) :
    euclidNorm3 (x - z) ≤ euclidNorm3 (x - y) + euclidNorm3 (y - z) := by
  have : x - z = (x - y) + (y - z) := by abel
  rw [this]; exact euclidNorm3_add_le _ _

lemma norm_pi_le_euclidNorm3 (u : Vec3) : ‖u‖ ≤ euclidNorm3 u := by
  rw [pi_norm_le_iff_of_nonneg (euclidNorm3_nonneg u)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, euclidNorm3_eq_sqrt]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j : Fin 3 => (u j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma euclidNorm3_le_two_mul_norm_pi (u : Vec3) : euclidNorm3 u ≤ 2 * ‖u‖ := by
  have hsq : euclidSqFin 3 u ≤ (2 * ‖u‖) ^ 2 := by
    have h0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0)
    have h1 : (u 1) ^ 2 ≤ ‖u‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1)
    have h2 : (u 2) ^ 2 ≤ ‖u‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 2)
    unfold euclidSqFin; simp only [Fin.sum_univ_three]; nlinarith
  have habs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), ← euclidNorm3_eq_sqrt] at habs

/-- Open Euclidean `L²` ball `{x ∈ ℝ³ | 0 < R ∧ |x - c|² < R²}`. -/
def euclidBall3 (c : Vec3) (R : ℝ) : Set Vec3 :=
  {x : Vec3 | 0 < R ∧ euclidSqFin 3 (x - c) < R ^ 2}

/-- Closed Euclidean `L²` ball `{x ∈ ℝ³ | 0 ≤ R ∧ |x - c|² ≤ R²}`. -/
def euclidClosedBall3 (c : Vec3) (R : ℝ) : Set Vec3 :=
  {x : Vec3 | 0 ≤ R ∧ euclidSqFin 3 (x - c) ≤ R ^ 2}

lemma isOpen_euclidBall3 (c : Vec3) (R : ℝ) : IsOpen (euclidBall3 c R) :=
  isOpen_const.inter (isOpen_lt (contDiff_euclidSqFin_sub 3 c).continuous continuous_const)

lemma isClosed_euclidClosedBall3 (c : Vec3) (R : ℝ) : IsClosed (euclidClosedBall3 c R) :=
  isClosed_const.inter (isClosed_le (contDiff_euclidSqFin_sub 3 c).continuous continuous_const)

lemma isCompact_euclidClosedBall3 (c : Vec3) (R : ℝ) : IsCompact (euclidClosedBall3 c R) := by
  by_cases hR : 0 ≤ R
  · refine (isCompact_closedBall c R).of_isClosed_subset (isClosed_euclidClosedBall3 c R) ?_
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_pi_le_euclidNorm3 (x - c)).trans ?_
    have habs := Real.sqrt_le_sqrt hx.2
    rwa [Real.sqrt_sq hR, ← euclidNorm3_eq_sqrt] at habs
  · have hemp : euclidClosedBall3 c R = ∅ := by
      ext x; simp [euclidClosedBall3, hR]
    rw [hemp]; exact isCompact_empty

lemma mem_euclidBall3_self (c : Vec3) {R : ℝ} (hR : 0 < R) : c ∈ euclidBall3 c R := by
  refine ⟨hR, ?_⟩
  have h0 : euclidSqFin 3 (c - c) = 0 := by unfold euclidSqFin; simp
  rw [h0]; exact sq_pos_of_pos hR

lemma mem_euclidBall3_iff_norm {x c : Vec3} {R : ℝ} (hR : 0 < R) :
    x ∈ euclidBall3 c R ↔ euclidNorm3 (x - c) < R := by
  refine ⟨fun hx => ?_, fun hx => ⟨hR, ?_⟩⟩
  · rw [euclidNorm3_eq_sqrt]
    exact (Real.sqrt_lt_sqrt_iff (euclidSqFin_nonneg 3 _)).mpr hx.2 |>.trans_eq (Real.sqrt_sq (le_of_lt hR))
  · have := mul_self_lt_mul_self (euclidNorm3_nonneg _) hx
    rwa [← sq, ← sq, sq_euclidNorm3'] at this

lemma mem_euclidClosedBall3_iff_norm {x c : Vec3} {R : ℝ} (hR : 0 ≤ R) :
    x ∈ euclidClosedBall3 c R ↔ euclidNorm3 (x - c) ≤ R := by
  refine ⟨fun hx => ?_, fun hx => ⟨hR, ?_⟩⟩
  · have habs := Real.sqrt_le_sqrt hx.2
    rwa [Real.sqrt_sq hR, ← euclidNorm3_eq_sqrt] at habs
  · have := mul_self_le_mul_self (euclidNorm3_nonneg _) hx
    rwa [← sq, ← sq, sq_euclidNorm3'] at this

/-- Exterior normal cone `N_A(p) ⊆ ℝ³` of a subset `A ⊆ ℝ³` at `p ∈ ℝ³` (Radu `(4.13)`):
`α ∈ extNormalCone3 A p` iff `α · (y - p) ≤ C |y - p|²` for all `y ∈ A` near `p`. -/
def extNormalCone3 (A : Set Vec3) (p : Vec3) : Set Vec3 :=
  {α : Vec3 |
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧
      ∀ y ∈ A ∩ euclidBall3 p r, euclidDot3 α (y - p) ≤ C * euclidSqFin 3 (y - p)}

lemma zero_mem_extNormalCone3 (A : Set Vec3) (p : Vec3) :
    (0 : Vec3) ∈ extNormalCone3 A p := by
  refine ⟨1, 0, zero_lt_one, le_rfl, fun y _ => ?_⟩
  unfold euclidDot3; simp

lemma extNormalCone3_smul {A : Set Vec3} {p α : Vec3} (hα : α ∈ extNormalCone3 A p)
    {t : ℝ} (ht : 0 ≤ t) :
    t • α ∈ extNormalCone3 A p := by
  obtain ⟨r, C, hr, hC, hbd⟩ := hα
  refine ⟨r, t * C, hr, mul_nonneg ht hC, fun y hy => ?_⟩
  have hlin : euclidDot3 (t • α) (y - p) = t * euclidDot3 α (y - p) := by
    unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  rw [hlin, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd y hy) ht

lemma extNormalCone3_add {A : Set Vec3} {p α β : Vec3}
    (hα : α ∈ extNormalCone3 A p) (hβ : β ∈ extNormalCone3 A p) :
    α + β ∈ extNormalCone3 A p := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hbd₁⟩ := hα
  obtain ⟨r₂, C₂, hr₂, hC₂, hbd₂⟩ := hβ
  refine ⟨min r₁ r₂, C₁ + C₂, lt_min hr₁ hr₂, add_nonneg hC₁ hC₂, fun y ⟨hyA, hyB⟩ => ?_⟩
  have hy₁ : y ∈ A ∩ euclidBall3 p r₁ :=
    ⟨hyA, hr₁, lt_of_lt_of_le hyB.2 (sq_le_sq' (by linarith [lt_min hr₁ hr₂]) (min_le_left _ _))⟩
  have hy₂ : y ∈ A ∩ euclidBall3 p r₂ :=
    ⟨hyA, hr₂, lt_of_lt_of_le hyB.2 (sq_le_sq' (by linarith [lt_min hr₁ hr₂]) (min_le_right _ _))⟩
  have hlin : euclidDot3 (α + β) (y - p) = euclidDot3 α (y - p) + euclidDot3 β (y - p) := by
    unfold euclidDot3; simp only [Pi.add_apply, Fin.sum_univ_three]; ring
  rw [hlin, add_mul]
  exact add_le_add (hbd₁ y hy₁) (hbd₂ y hy₂)

/-- Linear-chart invariance of `extNormalCone3` under `q(x) = q₀ + L *ᵥ x` (`IsUnit L.det`). -/
lemma mem_extNormalCone3_linearChart_iff
    {H : Set Vec3} {q₀ : Vec3} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det)
    {x_p α_q : Vec3} :
    α_q ∈ extNormalCone3 H (q₀ + L.mulVec x_p) ↔
      L.transpose.mulVec α_q ∈ extNormalCone3 {x : Vec3 | q₀ + L.mulVec x ∈ H} x_p := by
  let H_L : Set Vec3 := {x : Vec3 | q₀ + L.mulVec x ∈ H}
  have hmul_inv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL
  have hinv_mul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
  let M_L : ℝ := (∑ i : Fin 3, ∑ j : Fin 3, (L i j) ^ 2) + 1
  let M_inv : ℝ := (∑ i : Fin 3, ∑ j : Fin 3, (L⁻¹ i j) ^ 2) + 1
  have hML_pos : 0 < M_L := by
    dsimp [M_L]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (L i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hMinv_pos : 0 < M_inv := by
    dsimp [M_inv]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (L⁻¹ i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hmat_bound : ∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3),
      euclidSqFin 3 (B.mulVec v) ≤
        ((∑ i : Fin 3, ∑ j : Fin 3, (B i j) ^ 2) + 1) * euclidSqFin 3 v := by
    intro B v
    have hi : ∀ i : Fin 3, (B.mulVec v i) ^ 2 ≤
        (∑ j : Fin 3, (B i j) ^ 2) * euclidSqFin 3 v := by
      intro i
      have hcs := euclidDot3_cauchy_schwarz_sq (fun j => B i j) v
      simpa [Matrix.mulVec, dotProduct, euclidDot3, euclidSqFin] using hcs
    have hsum := Finset.sum_le_sum (s := univ) fun i _ => hi i
    rw [← Finset.sum_mul] at hsum
    have hnn := euclidSqFin_nonneg 3 v
    unfold euclidSqFin at hsum hnn ⊢
    nlinarith
  have hL_sq : ∀ v : Vec3, euclidSqFin 3 (L.mulVec v) ≤ M_L * euclidSqFin 3 v :=
    hmat_bound L
  have hLinv_sq : ∀ w : Vec3, euclidSqFin 3 (L⁻¹.mulVec w) ≤ M_inv * euclidSqFin 3 w :=
    hmat_bound L⁻¹
  have hdot_L : ∀ v : Vec3, euclidDot3 (L.transpose.mulVec α_q) v =
      euclidDot3 α_q (L.mulVec v) := by
    intro v; unfold euclidDot3 Matrix.mulVec dotProduct
    simp only [Matrix.transpose_apply, Fin.sum_univ_three]; ring
  constructor
  · rintro ⟨r, C, hr, hC, hbd⟩
    let r' : ℝ := r / Real.sqrt M_L
    have hr' : 0 < r' := div_pos hr (Real.sqrt_pos.mpr hML_pos)
    refine ⟨r', C * M_L, hr', mul_nonneg hC (le_of_lt hML_pos), fun x ⟨hxH, _, hxB⟩ => ?_⟩
    let y : Vec3 := q₀ + L.mulVec x
    have hdiff : y - (q₀ + L.mulVec x_p) = L.mulVec (x - x_p) := by
      dsimp [y]; ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hyB : y ∈ euclidBall3 (q₀ + L.mulVec x_p) r := by
      refine ⟨hr, ?_⟩
      rw [hdiff]
      have h1 := hL_sq (x - x_p)
      have hr'2 : r' ^ 2 = r ^ 2 / M_L := by
        dsimp [r']; rw [div_pow, Real.sq_sqrt (le_of_lt hML_pos)]
      rw [hr'2] at hxB
      have h2 := (lt_div_iff₀ hML_pos).mp hxB
      linarith
    rw [hdot_L, ← hdiff]
    calc euclidDot3 α_q (y - (q₀ + L.mulVec x_p))
        ≤ C * euclidSqFin 3 (y - (q₀ + L.mulVec x_p)) := hbd y ⟨hxH, hyB⟩
      _ = C * euclidSqFin 3 (L.mulVec (x - x_p)) := by rw [hdiff]
      _ ≤ C * (M_L * euclidSqFin 3 (x - x_p)) :=
          mul_le_mul_of_nonneg_left (hL_sq _) hC
      _ = (C * M_L) * euclidSqFin 3 (x - x_p) := by ring
  · rintro ⟨r', C', hr', hC', hbd'⟩
    let r : ℝ := r' / Real.sqrt M_inv
    have hr : 0 < r := div_pos hr' (Real.sqrt_pos.mpr hMinv_pos)
    refine ⟨r, C' * M_inv, hr, mul_nonneg hC' (le_of_lt hMinv_pos), fun y ⟨hyH, _, hyB⟩ => ?_⟩
    let x : Vec3 := L⁻¹.mulVec (y - q₀)
    have hy_eq : q₀ + L.mulVec x = y := by
      dsimp [x]; rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]; abel
    have hxdiff : x - x_p = L⁻¹.mulVec (y - (q₀ + L.mulVec x_p)) := by
      have hsub : y - (q₀ + L.mulVec x_p) = (y - q₀) - L.mulVec x_p := by abel
      rw [hsub, Matrix.mulVec_sub (L⁻¹) (y - q₀), Matrix.mulVec_mulVec, hmul_inv,
        Matrix.one_mulVec]
    have hxB : x ∈ euclidBall3 x_p r' := by
      refine ⟨hr', ?_⟩
      rw [hxdiff]
      have h1 := hLinv_sq (y - (q₀ + L.mulVec x_p))
      have hr2 : r ^ 2 = r' ^ 2 / M_inv := by
        dsimp [r]; rw [div_pow, Real.sq_sqrt (le_of_lt hMinv_pos)]
      rw [hr2] at hyB
      have h2 := (lt_div_iff₀ hMinv_pos).mp hyB
      linarith
    have hxH : x ∈ H_L := by show q₀ + L.mulVec x ∈ H; rwa [hy_eq]
    have hdiff_y : y - (q₀ + L.mulVec x_p) = L.mulVec (x - x_p) := by
      rw [← hy_eq]; ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hdot_y : euclidDot3 α_q (y - (q₀ + L.mulVec x_p)) =
        euclidDot3 (L.transpose.mulVec α_q) (x - x_p) := by
      rw [hdiff_y, hdot_L]
    rw [hdot_y]
    calc euclidDot3 (L.transpose.mulVec α_q) (x - x_p)
        ≤ C' * euclidSqFin 3 (x - x_p) := hbd' x ⟨hxH, hxB⟩
      _ = C' * euclidSqFin 3 (L⁻¹.mulVec (y - (q₀ + L.mulVec x_p))) := by rw [hxdiff]
      _ ≤ C' * (M_inv * euclidSqFin 3 (y - (q₀ + L.mulVec x_p))) :=
          mul_le_mul_of_nonneg_left (hLinv_sq _) hC'
      _ = (C' * M_inv) * euclidSqFin 3 (y - (q₀ + L.mulVec x_p)) := by ring

/-- Euclidean distance `dist_eucl(x, A) = inf_{y ∈ A} |y - x|` to a nonempty closed set `A ⊆ ℝ³`. -/
def euclidDistSet3 (A : Set Vec3) (x : Vec3) : ℝ :=
  sInf ((fun y : Vec3 => euclidNorm3 (y - x)) '' A)

lemma exists_euclid_nearest_of_isClosed
    {A : Set Vec3} (hA_closed : IsClosed A) {a₀ : Vec3} (ha₀ : a₀ ∈ A) (x : Vec3) :
    (∃ p ∈ A, euclidNorm3 (p - x) = euclidDistSet3 A x) ∧
    (∀ y ∈ A, euclidDistSet3 A x ≤ euclidNorm3 (y - x)) ∧
    0 ≤ euclidDistSet3 A x := by
  let R : ℝ := euclidNorm3 (a₀ - x)
  have hR_nn : 0 ≤ R := euclidNorm3_nonneg _
  let K : Set Vec3 := A ∩ euclidClosedBall3 x R
  have hK_cpt : IsCompact K := (isCompact_euclidClosedBall3 x R).inter_left hA_closed
  have ha₀_K : a₀ ∈ K := ⟨ha₀, (mem_euclidClosedBall3_iff_norm hR_nn).mpr le_rfl⟩
  have hcont : Continuous (fun y : Vec3 => euclidNorm3 (y - x)) :=
    Real.continuous_sqrt.comp (contDiff_euclidSqFin_sub 3 x).continuous
  obtain ⟨p, hpK, hp_min⟩ := hK_cpt.exists_isMinOn ⟨a₀, ha₀_K⟩ hcont.continuousOn
  have hp_le_all : ∀ y ∈ A, euclidNorm3 (p - x) ≤ euclidNorm3 (y - x) := by
    intro y hyA
    by_cases hyR : euclidNorm3 (y - x) ≤ R
    · exact hp_min ⟨hyA, (mem_euclidClosedBall3_iff_norm hR_nn).mpr hyR⟩
    · push Not at hyR
      have hpR : euclidNorm3 (p - x) ≤ R :=
        (mem_euclidClosedBall3_iff_norm hR_nn).mp hpK.2
      exact hpR.trans (le_of_lt hyR)
  have hbdd : BddBelow ((fun y : Vec3 => euclidNorm3 (y - x)) '' A) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact euclidNorm3_nonneg _⟩
  have hinf_eq : euclidDistSet3 A x = euclidNorm3 (p - x) := by
    unfold euclidDistSet3
    refine le_antisymm (csInf_le hbdd ⟨p, hpK.1, rfl⟩) ?_
    refine le_csInf ⟨euclidNorm3 (a₀ - x), a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨y, hyA, rfl⟩
    exact hp_le_all y hyA
  refine ⟨⟨p, hpK.1, hinf_eq.symm⟩, fun y hy => ?_, ?_⟩
  · rw [hinf_eq]; exact hp_le_all y hy
  · rw [hinf_eq]; exact euclidNorm3_nonneg _

lemma euclidDistSet3_lipschitz
    {A : Set Vec3} (hA_closed : IsClosed A) {a₀ : Vec3} (ha₀ : a₀ ∈ A) (x₁ x₂ : Vec3) :
    |euclidDistSet3 A x₁ - euclidDistSet3 A x₂| ≤ euclidNorm3 (x₁ - x₂) := by
  obtain ⟨⟨p₁, hp₁A, hp₁⟩, hle₁, _⟩ := exists_euclid_nearest_of_isClosed hA_closed ha₀ x₁
  obtain ⟨⟨p₂, hp₂A, hp₂⟩, hle₂, _⟩ := exists_euclid_nearest_of_isClosed hA_closed ha₀ x₂
  rw [abs_le]
  constructor
  · have h := hle₂ p₁ hp₁A
    have htri : euclidNorm3 (p₁ - x₂) ≤ euclidNorm3 (p₁ - x₁) + euclidNorm3 (x₁ - x₂) :=
      euclidNorm3_triangle p₁ x₁ x₂
    rw [hp₁] at htri
    linarith
  · have h := hle₁ p₂ hp₂A
    have htri : euclidNorm3 (p₂ - x₁) ≤ euclidNorm3 (p₂ - x₂) + euclidNorm3 (x₂ - x₁) :=
      euclidNorm3_triangle p₂ x₂ x₁
    rw [hp₂, euclidNorm3_sub_comm x₂ x₁] at htri
    linarith

/-- **Federer Positive Local Euclidean Reach Theorem** (`Trans. Amer. Math. Soc.` 93 (1959),
Theorem 4.8(6),(7),(12); Radu Lemma 4.3 `(i)–(ii)` & `(4.14)`, `(4.26)–(4.27)`):
if `A ⊆ ℝ³` is closed with `0 ∈ frontier A`, `0 < R₀ < r₀ / 4`, and no open Euclidean ball
`euclidBall3 c R` (`c ∈ euclidBall3 0 r₀ \ A`, `0 < R < 2 * R₀`) disjoint from `A` contains two
distinct points of `A` on its boundary `{y | |y - c| = R}`, then for every
`p ∈ frontier A ∩ euclidBall3 0 (r₀ / 2)`:
1. every unit vector `ν ∈ extNormalCone3 A p` (`euclidSqFin 3 ν = 1`) satisfies
   `R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))` and
   `euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p)` for all `y ∈ A`;
2. `extNormalCone3 A p` contains a unit vector (`extNormalCone3 A p ≠ {0}`); and
3. `extNormalCone3 A` is closed under sequential limits `(p_k, α_k) → (p, α)` with
   `p_k ∈ frontier A ∩ euclidBall3 0 (r₀ / 2)` and `α_k ∈ extNormalCone3 A p_k`. -/
theorem positive_reach_normal_cone_props3
    {A : Set Vec3} (hA_closed : IsClosed A) (h0_A : (0 : Vec3) ∈ A)
    {r₀ R₀ : ℝ} (hr₀_pos : 0 < r₀) (hR₀_pos : 0 < R₀) (hR₀_lt : 4 * R₀ < r₀)
    (h_unique_proj : ∀ c ∈ euclidBall3 0 r₀ \ A, ∀ R : ℝ, 0 < R → R < 2 * R₀ →
      (∀ y ∈ A, R ≤ euclidNorm3 (y - c)) →
      ∀ p₁ ∈ A, ∀ p₂ ∈ A,
        euclidNorm3 (p₁ - c) = R → euclidNorm3 (p₂ - c) = R → p₁ = p₂) :
    (∀ p ∈ frontier A ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3,
      euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 A p ↔
        ∀ y ∈ A, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 A p →
        ∀ y ∈ A, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p))) ∧
    (∀ p ∈ frontier A ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 A p, euclidSqFin 3 ν = 1) ∧
    (∀ {p : Vec3}, p ∈ frontier A ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier A ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 A (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) →
        Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 A p) := by
  obtain ⟨d_A, hd_A_def⟩ : ∃ d_A : Vec3 → ℝ, d_A = euclidDistSet3 A := ⟨_, rfl⟩
  have hd_A_lip : ∀ x₁ x₂ : Vec3, |d_A x₁ - d_A x₂| ≤ euclidNorm3 (x₁ - x₂) := by
    intro x₁ x₂; rw [hd_A_def]; exact euclidDistSet3_lipschitz hA_closed h0_A x₁ x₂
  have hd_A_cont : Continuous d_A := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / 3, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hlip := hd_A_lip y x
    have hnorm : euclidNorm3 (y - x) ≤ 2 * ‖y - x‖ := euclidNorm3_le_two_mul_norm_pi (y - x)
    rw [dist_eq_norm] at hy
    linarith
  have hex_proj : ∀ x : Vec3, ∃ p ∈ A, euclidNorm3 (p - x) = d_A x := by
    intro x; rw [hd_A_def]; exact (exists_euclid_nearest_of_isClosed hA_closed h0_A x).1
  choose projA hproj_mem hproj_dist using hex_proj
  have hd_A_le : ∀ x : Vec3, ∀ y ∈ A, d_A x ≤ euclidNorm3 (y - x) := by
    intro x; rw [hd_A_def]; exact (exists_euclid_nearest_of_isClosed hA_closed h0_A x).2.1
  have hd_A_nn : ∀ x : Vec3, 0 ≤ d_A x := by
    intro x; rw [hd_A_def]; exact (exists_euclid_nearest_of_isClosed hA_closed h0_A x).2.2
  clear hd_A_def
  have hd_A_pos_of_not_mem : ∀ {x : Vec3}, x ∉ A → 0 < d_A x := by
    intro x hx
    refine lt_of_le_of_ne (hd_A_nn x) fun h0 => hx ?_
    have h1 := hproj_dist x
    rw [← h0] at h1
    have heq : projA x - x = 0 := (euclidNorm3_eq_zero_iff _).mp h1
    have : x = projA x := (sub_eq_zero.mp heq).symm
    rw [this]; exact hproj_mem x
  -- Uniqueness of nearest point on `U_{2R} = {x ∈ euclidBall3 0 r₀ \ A | d_A x < 2 * R₀}`
  let U_reach : Set Vec3 := {x ∈ euclidBall3 0 r₀ \ A | d_A x < 2 * R₀}
  have hU_reach_open : IsOpen U_reach :=
    ((isOpen_euclidBall3 0 r₀).sdiff hA_closed).inter
      (isOpen_lt hd_A_cont continuous_const)
  have hproj_unique : ∀ {x : Vec3}, x ∈ U_reach → ∀ q ∈ A,
      euclidNorm3 (q - x) ≤ d_A x → q = projA x := by
    intro x ⟨hxB, hx_lt⟩ q hqA hq_le
    have hq_eq : euclidNorm3 (q - x) = d_A x := le_antisymm hq_le (hd_A_le x q hqA)
    exact h_unique_proj x hxB (d_A x) (hd_A_pos_of_not_mem hxB.2) hx_lt
      (hd_A_le x) q hqA (projA x) (hproj_mem x) hq_eq (hproj_dist x)
  -- Continuity of `projA` at every `x ∈ U_reach`
  have hproj_contAt : ∀ {x : Vec3}, x ∈ U_reach → ContinuousAt projA x := by
    intro x hx
    by_contra hnot_cont
    rw [Metric.continuousAt_iff] at hnot_cont
    push Not at hnot_cont
    obtain ⟨ε, hε_pos, hbad⟩ := hnot_cont
    have hseq : ∀ n : ℕ, ∃ z : Vec3, dist z x < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (projA z) (projA x) :=
      fun n => hbad (1 / ((n : ℝ) + 1)) (by positivity)
    choose z_seq hz_dist hz_far using hseq
    have hz_tend : Tendsto z_seq atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn => (hz_dist n).trans ?_⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (one_div_pos.mpr hδ) hN
      have hn_gt : 1 / δ < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hδ).mp hn_gt |>.trans_eq (mul_comm _ _))
    let K_box : Set Vec3 := A ∩ euclidClosedBall3 x (2 * R₀ + 2)
    have hK_box_cpt : IsCompact K_box :=
      (isCompact_euclidClosedBall3 x (2 * R₀ + 2)).inter_left hA_closed
    have hev_in_K : ∀ᶠ n in atTop, projA (z_seq n) ∈ K_box := by
      have hev1 : ∀ᶠ n in atTop, z_seq n ∈ U_reach :=
        hz_tend.eventually (hU_reach_open.mem_nhds hx)
      have hev2 : ∀ᶠ n in atTop, dist (z_seq n) x < 1 :=
        hz_tend.eventually (Metric.ball_mem_nhds x zero_lt_one)
      filter_upwards [hev1, hev2] with n hn1 hn2
      refine ⟨hproj_mem (z_seq n), (mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_⟩
      have htri := euclidNorm3_triangle (projA (z_seq n)) (z_seq n) x
      rw [hproj_dist (z_seq n)] at htri
      have hzx : euclidNorm3 (z_seq n - x) ≤ 2 := by
        have h1 := euclidNorm3_le_two_mul_norm_pi (z_seq n - x)
        rw [dist_eq_norm] at hn2
        linarith
      linarith [hn1.2]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_in_K
    obtain ⟨q_lim, hq_K, φ, hφ_mono, hφ_lim⟩ :=
      hK_box_cpt.tendsto_subseq (x := fun k => projA (z_seq (k + N₀)))
        fun k => hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hsub_z : Tendsto (fun k => z_seq (φ k + N₀)) atTop (𝓝 x) :=
      hz_tend.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
    have hφ_lim' : Tendsto (fun k => projA (z_seq (φ k + N₀))) atTop (𝓝 q_lim) := hφ_lim
    have hd_sub_lim : Tendsto (fun k => euclidNorm3 (projA (z_seq (φ k + N₀)) - z_seq (φ k + N₀)))
        atTop (𝓝 (euclidNorm3 (q_lim - x))) :=
      (continuous_euclidNorm3.tendsto (q_lim - x)).comp (hφ_lim'.sub hsub_z)
    have hd_sub_lim2 : Tendsto (fun k => d_A (z_seq (φ k + N₀))) atTop (𝓝 (d_A x)) :=
      (hd_A_cont.tendsto x).comp hsub_z
    have hfn_eq : (fun k => euclidNorm3 (projA (z_seq (φ k + N₀)) - z_seq (φ k + N₀))) =
        fun k => d_A (z_seq (φ k + N₀)) := by
      ext k; exact hproj_dist _
    rw [hfn_eq] at hd_sub_lim
    have hq_dist : euclidNorm3 (q_lim - x) = d_A x := tendsto_nhds_unique hd_sub_lim hd_sub_lim2
    have hq_eq : q_lim = projA x := hproj_unique hx q_lim hq_K.1 (le_of_eq hq_dist)
    rw [hq_eq] at hφ_lim'
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hφ_lim' ε hε_pos)
    have hlt := hk k le_rfl
    linarith [hz_far (φ k + N₀)]
  -- Fréchet differentiability `HasFDerivAt d_A (euclidDot3CLM ((d_A x)⁻¹ • (x - projA x))) x` on `U_reach`
  have hd_A_fderiv : ∀ {x : Vec3}, x ∈ U_reach →
      HasFDerivAt d_A (euclidDot3CLM ((d_A x)⁻¹ • (x - projA x))) x := by
    intro x hx
    let d := d_A x
    let p := projA x
    have hd_pos : 0 < d := hd_A_pos_of_not_mem hx.1.2
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    let u : Vec3 := d⁻¹ • (x - p)
    have hu_sq : euclidSqFin 3 u = 1 := by
      dsimp [u, d, p]
      rw [euclidSq3_smul, ← sq_euclidNorm3', euclidNorm3_sub_comm, hproj_dist x]
      have hd_ne' : d_A x ≠ 0 := hd_ne
      field_simp [hd_ne']
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε_pos
    have hproj_ca := hproj_contAt hx
    -- Continuity gives `|projA (x + h) - p| < d * ε / 16` and `d / 2 < d_A (x + h)` for small `h`
    have hev_proj : ∀ᶠ h in 𝓝 (0 : Vec3), euclidNorm3 (projA (x + h) - p) < min (d / 4) (d * ε / 16) := by
      have hmin_pos : 0 < min (d / 4) (d * ε / 16) := lt_min (by positivity) (by positivity)
      have hadd0 : ContinuousAt (fun h : Vec3 => x + h) 0 :=
        continuousAt_const.add continuousAt_id
      have hca : ContinuousAt (fun h : Vec3 => projA (x + h)) 0 := by
        have h1 : ContinuousAt projA (x + 0) := by simpa using hproj_ca
        exact h1.comp hadd0
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hca
        (min (d / 4) (d * ε / 16) / 3) (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hδ] with h hh
      have h1 := hb hh
      simp only [add_zero] at h1
      rw [dist_eq_norm] at h1
      have h2 := euclidNorm3_le_two_mul_norm_pi (projA (x + h) - p)
      dsimp [p] at h2 ⊢
      linarith
    filter_upwards [hev_proj, Metric.ball_mem_nhds (0 : Vec3)
      (lt_min (by positivity : 0 < d / 8) (by positivity : 0 < d * ε / 32))] with h hproj_close hh_ball
    rw [mem_ball, dist_eq_norm, sub_zero] at hh_ball
    have hh_eucl : euclidNorm3 h ≤ 2 * ‖h‖ := euclidNorm3_le_two_mul_norm_pi h
    have hh_lt_d4 : euclidNorm3 h < d / 4 := by
      have : ‖h‖ < d / 8 := lt_of_lt_of_le hh_ball (min_le_left _ _)
      linarith
    have hh_lt_dε16 : euclidNorm3 h < d * ε / 16 := by
      have : ‖h‖ < d * ε / 32 := lt_of_lt_of_le hh_ball (min_le_right _ _)
      linarith
    rw [euclidDot3CLM_apply, Real.norm_eq_abs]
    -- Upper bound: `d_A (x + h) - d - u · h ≤ |h|² / d ≤ (ε / 2) * ‖h‖`
    have hupper : d_A (x + h) - d - euclidDot3 u h ≤ (ε / 2) * ‖h‖ := by
      have hle_p : d_A (x + h) ≤ euclidNorm3 (x + h - p) := by
        rw [euclidNorm3_sub_comm]; exact hd_A_le (x + h) p (hproj_mem x)
      have hexp_p : euclidSqFin 3 (x + h - p) =
          d ^ 2 + 2 * d * euclidDot3 u h + euclidSqFin 3 h := by
        have hrew : x + h - p = d • u + h := by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]; abel
        rw [hrew, euclidSq3_add, euclidSq3_smul, hu_sq, mul_one]
        have hdu : euclidDot3 (d • u) h = d * euclidDot3 u h := by
          unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hdu]; ring
      have hdu_ge : -d / 4 ≤ euclidDot3 u h := by
        have hcs := abs_euclidDot3_le u h
        rw [hu_sq, Real.sqrt_one, one_mul, ← euclidNorm3_eq_sqrt] at hcs
        have := (abs_le.mp hcs).1
        linarith
      have hsum_pos : 0 < d + euclidDot3 u h := by linarith
      have hsq_cmp : (euclidNorm3 (x + h - p)) ^ 2 ≤
          (d + euclidDot3 u h + euclidSqFin 3 h / d) ^ 2 := by
        rw [sq_euclidNorm3', hexp_p]
        have hmid : 0 ≤ 2 * (d + euclidDot3 u h) * (euclidSqFin 3 h / d) - euclidSqFin 3 h := by
          have h2 : 2 * (d + euclidDot3 u h) * (euclidSqFin 3 h / d) ≥
              2 * ((3 / 4 : ℝ) * d) * (euclidSqFin 3 h / d) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (euclidSqFin_nonneg 3 h) (le_of_lt hd_pos))
          have hcanc : 2 * ((3 / 4 : ℝ) * d) * (euclidSqFin 3 h / d) =
              (3 / 2 : ℝ) * euclidSqFin 3 h := by field_simp [hd_ne]; ring
          rw [hcanc] at h2
          linarith [euclidSqFin_nonneg 3 h]
        have hexp_rhs : (d + euclidDot3 u h + euclidSqFin 3 h / d) ^ 2 =
            d ^ 2 + 2 * d * euclidDot3 u h +
              2 * (d + euclidDot3 u h) * (euclidSqFin 3 h / d) +
              (euclidDot3 u h) ^ 2 + (euclidSqFin 3 h / d) ^ 2 := by ring
        rw [hexp_rhs]
        linarith [sq_nonneg (euclidDot3 u h), sq_nonneg (euclidSqFin 3 h / d)]
      have hrhs_nn : 0 ≤ d + euclidDot3 u h + euclidSqFin 3 h / d :=
        add_nonneg (le_of_lt hsum_pos) (div_nonneg (euclidSqFin_nonneg 3 h) (le_of_lt hd_pos))
      have hnorm_cmp : euclidNorm3 (x + h - p) ≤ d + euclidDot3 u h + euclidSqFin 3 h / d := by
        have := Real.sqrt_le_sqrt hsq_cmp
        rwa [Real.sqrt_sq (euclidNorm3_nonneg _), Real.sqrt_sq hrhs_nn] at this
      have hqh_le : euclidSqFin 3 h / d ≤ (ε / 2) * ‖h‖ := by
        rw [← sq_euclidNorm3', sq, mul_div_assoc]
        have hdiv : euclidNorm3 h / d ≤ ε / 4 := by
          rw [div_le_iff₀ hd_pos]
          have : d * ε / 16 ≤ ε / 4 * d := by nlinarith [hd_pos, hε_pos]
          linarith [hh_lt_dε16]
        calc euclidNorm3 h * (euclidNorm3 h / d)
            ≤ (2 * ‖h‖) * (ε / 4) :=
              mul_le_mul hh_eucl hdiv (div_nonneg (euclidNorm3_nonneg _) (le_of_lt hd_pos))
                (by positivity)
          _ = (ε / 2) * ‖h‖ := by ring
      linarith
    -- Lower bound: `-(ε * ‖h‖) ≤ d_A (x + h) - d - u · h`
    have hlower : -(ε * ‖h‖) ≤ d_A (x + h) - d - euclidDot3 u h := by
      let p_h := projA (x + h)
      have ha_ge : d_A (x + h) = euclidNorm3 (x + h - p_h) := by
        rw [euclidNorm3_sub_comm]; exact (hproj_dist (x + h)).symm
      have hb_ge : d ≤ euclidNorm3 (x - p_h) := by
        rw [euclidNorm3_sub_comm]; exact hd_A_le x p_h (hproj_mem (x + h))
      let A_n := euclidNorm3 (x + h - p_h)
      let B_n := euclidNorm3 (x - p_h)
      have hB_pos : 0 < B_n := lt_of_lt_of_le hd_pos hb_ge
      have hAB_pos : 0 < A_n + B_n := add_pos_of_nonneg_of_pos (euclidNorm3_nonneg _) hB_pos
      have hdiff_AB : A_n - B_n = (2 * euclidDot3 (x - p_h) h + euclidSqFin 3 h) / (A_n + B_n) := by
        have hsqA : A_n ^ 2 = B_n ^ 2 + 2 * euclidDot3 (x - p_h) h + euclidSqFin 3 h := by
          dsimp [A_n, B_n]
          rw [sq_euclidNorm3', sq_euclidNorm3']
          have hrew : x + h - p_h = (x - p_h) + h := by abel
          rw [hrew, euclidSq3_add]
        rw [eq_div_iff (ne_of_gt hAB_pos)]
        nlinarith
      have hge_diff : d_A (x + h) - d ≥ A_n - B_n := by linarith
      have hBn_d : |B_n - d| ≤ euclidNorm3 (p_h - p) := by
        have h1 : B_n ≤ d + euclidNorm3 (p - p_h) := by
          dsimp [B_n]
          have hdp : d = euclidNorm3 (x - p) := by
            rw [euclidNorm3_sub_comm]; exact (hproj_dist x).symm
          rw [hdp]; exact euclidNorm3_triangle x p p_h
        rw [euclidNorm3_sub_comm p p_h] at h1
        rw [abs_le]; constructor <;> linarith [hb_ge, euclidNorm3_nonneg (p_h - p)]
      have hAn_Bn : |A_n - B_n| ≤ euclidNorm3 h := by
        dsimp [A_n, B_n]
        have h1 := euclidNorm3_add_le (x - p_h) h
        have h2 := euclidNorm3_add_le ((x - p_h) + h) (-h)
        have hrew : x + h - p_h = (x - p_h) + h := by abel
        rw [hrew]; rw [add_neg_cancel_right, euclidNorm3_neg] at h2
        rw [abs_le]; constructor <;> linarith
      have htri_abs : |A_n + B_n - 2 * d| ≤ |A_n - B_n| + 2 * |B_n - d| := by
        have : A_n + B_n - 2 * d = (A_n - B_n) + (B_n - d) + (B_n - d) := by ring
        rw [this]
        have h1 := abs_add_le ((A_n - B_n) + (B_n - d)) (B_n - d)
        have h2 := abs_add_le (A_n - B_n) (B_n - d)
        linarith
      have hAB_ge : (5 / 4 : ℝ) * d ≤ A_n + B_n := by
        have hph_lt : euclidNorm3 (p_h - p) < d / 4 :=
          lt_of_lt_of_le hproj_close (min_le_left _ _)
        have hle : |A_n + B_n - 2 * d| ≤ (3 / 4 : ℝ) * d := by linarith
        have := (abs_le.mp hle).1; linarith
      have hAB_ε : |A_n + B_n - 2 * d| ≤ (3 / 16 : ℝ) * (d * ε) := by
        have hph_ε : euclidNorm3 (p_h - p) < d * ε / 16 :=
          lt_of_lt_of_le hproj_close (min_le_right _ _)
        linarith
      have hrem_num :
          (2 * euclidDot3 (x - p_h) h + euclidSqFin 3 h) / (A_n + B_n) - euclidDot3 u h =
            (2 * euclidDot3 (p - p_h) h + euclidSqFin 3 h -
              (A_n + B_n - 2 * d) * euclidDot3 u h) / (A_n + B_n) := by
        have hxp : 2 * euclidDot3 (x - p_h) h =
            2 * d * euclidDot3 u h + 2 * euclidDot3 (p - p_h) h := by
          have hx_eq : x - p_h = d • u + (p - p_h) := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]; abel
          rw [hx_eq]; unfold euclidDot3
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hxp]
        field_simp [ne_of_gt hAB_pos]; ring
      have habs_rem :
          |(2 * euclidDot3 (x - p_h) h + euclidSqFin 3 h) / (A_n + B_n) - euclidDot3 u h| ≤
            ε * ‖h‖ := by
        rw [hrem_num, abs_div, abs_of_pos hAB_pos]
        have ht1 : |2 * euclidDot3 (p - p_h) h| ≤ ((2 / 16 : ℝ) * (d * ε)) * euclidNorm3 h := by
          rw [abs_mul, abs_of_pos two_pos]
          have hcs := abs_euclidDot3_le (p - p_h) h
          rw [← euclidNorm3_eq_sqrt, ← euclidNorm3_eq_sqrt, euclidNorm3_sub_comm p p_h] at hcs
          have hph_ε : euclidNorm3 (p_h - p) ≤ d * ε / 16 :=
            le_of_lt (lt_of_lt_of_le hproj_close (min_le_right _ _))
          calc 2 * |euclidDot3 (p - p_h) h|
              ≤ 2 * (euclidNorm3 (p_h - p) * euclidNorm3 h) := by linarith
            _ ≤ 2 * ((d * ε / 16) * euclidNorm3 h) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hph_ε (euclidNorm3_nonneg _)) two_pos.le
            _ = ((2 / 16 : ℝ) * (d * ε)) * euclidNorm3 h := by ring
        have ht2 : |(A_n + B_n - 2 * d) * euclidDot3 u h| ≤
            ((3 / 16 : ℝ) * (d * ε)) * euclidNorm3 h := by
          rw [abs_mul]
          have hcs := abs_euclidDot3_le u h
          rw [hu_sq, Real.sqrt_one, one_mul, ← euclidNorm3_eq_sqrt] at hcs
          exact mul_le_mul hAB_ε hcs (abs_nonneg _) (by positivity)
        have ht3 : |euclidSqFin 3 h| ≤ ((1 / 16 : ℝ) * (d * ε)) * euclidNorm3 h := by
          rw [abs_of_nonneg (euclidSqFin_nonneg 3 h), ← sq_euclidNorm3', sq]
          have hle16 : euclidNorm3 h ≤ (1 / 16 : ℝ) * (d * ε) := by linarith [hh_lt_dε16]
          exact mul_le_mul_of_nonneg_right hle16 (euclidNorm3_nonneg _)
        have hnum_le :
            |2 * euclidDot3 (p - p_h) h + euclidSqFin 3 h -
              (A_n + B_n - 2 * d) * euclidDot3 u h| ≤
              ((6 / 16 : ℝ) * (d * ε)) * euclidNorm3 h := by
          have h1 : |2 * euclidDot3 (p - p_h) h + euclidSqFin 3 h -
              (A_n + B_n - 2 * d) * euclidDot3 u h| ≤
              |2 * euclidDot3 (p - p_h) h + euclidSqFin 3 h| +
              |(A_n + B_n - 2 * d) * euclidDot3 u h| := by
            simpa [sub_eq_add_neg] using
              abs_add_le (2 * euclidDot3 (p - p_h) h + euclidSqFin 3 h)
                (-((A_n + B_n - 2 * d) * euclidDot3 u h))
          have h2 := abs_add_le (2 * euclidDot3 (p - p_h) h) (euclidSqFin 3 h)
          linarith
        rw [div_le_iff₀ hAB_pos]
        have hdεh_nn : 0 ≤ d * (ε * ‖h‖) := by positivity
        calc |2 * euclidDot3 (p - p_h) h + euclidSqFin 3 h -
                (A_n + B_n - 2 * d) * euclidDot3 u h|
            ≤ ((6 / 16 : ℝ) * (d * ε)) * (2 * ‖h‖) :=
              hnum_le.trans (mul_le_mul_of_nonneg_left hh_eucl (by positivity))
          _ = ((3 / 4 : ℝ) * d) * (ε * ‖h‖) := by ring
          _ ≤ ((5 / 4 : ℝ) * d) * (ε * ‖h‖) := by nlinarith
          _ ≤ (A_n + B_n) * (ε * ‖h‖) :=
              mul_le_mul_of_nonneg_right hAB_ge (by positivity : 0 ≤ ε * ‖h‖)
          _ = ε * ‖h‖ * (A_n + B_n) := by ring
      have hrem_ge := (abs_le.mp habs_rem).1
      linarith
    have hupper_full : d_A (x + h) - d - euclidDot3 u h ≤ ε * ‖h‖ :=
      hupper.trans (by nlinarith [norm_nonneg h, hε_pos])
    exact abs_le.mpr ⟨hlower, hupper_full⟩
  -- Key ray-propagation lemma: if `p ∈ A ∩ euclidBall3 0 (r₀ / 2)`, `|ν| = 1`, `0 < s₀ ≤ R₀`,
  -- and `d_A (p + s₀ • ν) ≥ s₀`, then `d_A (p + R₀ • ν) ≥ R₀`.
  have h_ray_propagate :
      ∀ {p ν : Vec3} {s₀ : ℝ},
        p ∈ A → p ∈ euclidBall3 0 (r₀ / 2) →
        euclidSqFin 3 ν = 1 →
        0 < s₀ → s₀ ≤ R₀ →
        (∀ y ∈ A, s₀ ≤ euclidNorm3 (y - (p + s₀ • ν))) →
        ∀ y ∈ A, R₀ ≤ euclidNorm3 (y - (p + R₀ • ν)) := by
    intro p ν s₀ hpA hpB hν_sq hs₀_pos hs₀_le hs₀_ray
    have hν_norm : euclidNorm3 ν = 1 := by
      rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
    have hp_norm : euclidNorm3 (p - 0) < r₀ / 2 :=
      (mem_euclidBall3_iff_norm (by positivity)).mp hpB
    let S_ray : Set ℝ :=
      {s : ℝ | s ∈ Ioc 0 R₀ ∧ ∀ y ∈ A, s ≤ euclidNorm3 (y - (p + s • ν))}
    have hs₀_mem : s₀ ∈ S_ray := ⟨⟨hs₀_pos, hs₀_le⟩, hs₀_ray⟩
    have hS_bdd : BddAbove S_ray := ⟨R₀, fun _ hs => hs.1.2⟩
    let s_star : ℝ := sSup S_ray
    have hs_star_ge : s₀ ≤ s_star := le_csSup hS_bdd hs₀_mem
    have hs_star_pos : 0 < s_star := lt_of_lt_of_le hs₀_pos hs_star_ge
    have hs_star_le : s_star ≤ R₀ := csSup_le ⟨s₀, hs₀_mem⟩ fun _ hs => hs.1.2
    have hs_star_ray : ∀ y ∈ A, s_star ≤ euclidNorm3 (y - (p + s_star • ν)) := by
      intro y hyA
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (s_star - euclidNorm3 (y - (p + s_star • ν))) / 3
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀_mem⟩ (by linarith : s_star - δ < s_star)
      have hs_le : s ≤ s_star := le_csSup hS_bdd hs_mem
      have htri : euclidNorm3 (y - (p + s • ν)) ≤
          euclidNorm3 (y - (p + s_star • ν)) + (s_star - s) := by
        have hrew : y - (p + s • ν) = (y - (p + s_star • ν)) + (s_star - s) • ν := by
          ext i; simp; ring
        rw [hrew]
        refine (euclidNorm3_add_le _ _).trans ?_
        rw [euclidNorm3_smul, hν_norm, mul_one, abs_of_nonneg (by linarith)]
      have hs_y := hs_mem.2 y hyA
      dsimp [δ] at hs_gt
      linarith
    -- Show `s_star = R₀` by closed-ball `d_A`-maximizer ray extension if `s_star < R₀`
    have hs_star_eq : s_star = R₀ := by
      refine le_antisymm hs_star_le ?_
      by_contra hlt_R₀
      push Not at hlt_R₀
      let c_star : Vec3 := p + s_star • ν
      let ε : ℝ := min (s_star / 2) ((R₀ - s_star) / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
      have hε_le1 : ε ≤ s_star / 2 := min_le_left _ _
      have hε_le2 : ε ≤ (R₀ - s_star) / 2 := min_le_right _ _
      have hdc_star : d_A c_star = s_star := by
        refine le_antisymm ?_ ?_
        · have h1 := hd_A_le c_star p hpA
          have h2 : p - c_star = -(s_star • ν) := by dsimp [c_star]; abel
          rw [h2, euclidNorm3_neg, euclidNorm3_smul, hν_norm, mul_one,
            abs_of_pos hs_star_pos] at h1
          exact h1
        · rw [← hproj_dist c_star]
          exact hs_star_ray (projA c_star) (hproj_mem c_star)
      let K_ε : Set Vec3 := euclidClosedBall3 c_star ε
      have hK_ε_sub : K_ε ⊆ U_reach := by
        intro z hz
        have hzc : euclidNorm3 (z - c_star) ≤ ε :=
          (mem_euclidClosedBall3_iff_norm (le_of_lt hε_pos)).mp hz
        have hlip := hd_A_lip z c_star
        rw [hdc_star] at hlip
        have hdz_pos : 0 < d_A z := by
          have := (abs_le.mp hlip).1; linarith
        have hdz_lt : d_A z < 2 * R₀ := by
          have := (abs_le.mp hlip).2; linarith
        have hz_notA : z ∉ A := by
          intro hzA
          have h0 := hd_A_le z z hzA
          have : euclidNorm3 (z - z) = 0 := (euclidNorm3_eq_zero_iff _).mpr (sub_self z)
          linarith
        have hz_ball0 : z ∈ euclidBall3 0 r₀ := by
          rw [mem_euclidBall3_iff_norm hr₀_pos]
          have ht1 := euclidNorm3_triangle z c_star p
          have ht2 := euclidNorm3_triangle z p 0
          have hcp : euclidNorm3 (c_star - p) = s_star := by
            have : c_star - p = s_star • ν := by dsimp [c_star]; abel
            rw [this, euclidNorm3_smul, hν_norm, mul_one, abs_of_pos hs_star_pos]
          linarith
        exact ⟨⟨hz_ball0, hz_notA⟩, hdz_lt⟩
      have hc_star_K : c_star ∈ K_ε :=
        (mem_euclidClosedBall3_iff_norm (le_of_lt hε_pos)).mpr
          (by rw [(euclidNorm3_eq_zero_iff _).mpr (sub_self _)]; exact le_of_lt hε_pos)
      obtain ⟨z₀, hz₀_K, hz₀_max⟩ :=
        (isCompact_euclidClosedBall3 c_star ε).exists_isMaxOn
          ⟨c_star, hc_star_K⟩ hd_A_cont.continuousOn
      have hz₀_U : z₀ ∈ U_reach := hK_ε_sub hz₀_K
      let d₀ : ℝ := d_A z₀
      let q₀ : Vec3 := projA z₀
      let u₀ : Vec3 := d₀⁻¹ • (z₀ - q₀)
      have hd₀_ge : s_star ≤ d₀ := by
        rw [← hdc_star]; exact hz₀_max hc_star_K
      have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hs_star_pos hd₀_ge
      have hu₀_sq : euclidSqFin 3 u₀ = 1 := by
        dsimp [u₀]; rw [euclidSq3_smul]
        have h1 : euclidSqFin 3 (z₀ - q₀) = d₀ ^ 2 := by
          rw [← sq_euclidNorm3', euclidNorm3_sub_comm, hproj_dist z₀]
        rw [h1]; field_simp [ne_of_gt hd₀_pos]
      have hu₀_norm : euclidNorm3 u₀ = 1 := by
        rw [euclidNorm3_eq_sqrt, hu₀_sq, Real.sqrt_one]
      -- Straight chord inside `K_ε` toward `z₁ = c_star + ε • u₀` forces `z₀ = c_star + ε • u₀`
      let z₁ : Vec3 := c_star + ε • u₀
      have hz₁_sub : z₁ - c_star = ε • u₀ := by dsimp [z₁]; abel
      have hz₀_norm_le : euclidNorm3 (z₀ - c_star) ≤ ε :=
        (mem_euclidClosedBall3_iff_norm (le_of_lt hε_pos)).mp hz₀_K
      have hseg_K : ∀ t ∈ Ioc (0 : ℝ) 1, z₀ + t • (z₁ - z₀) ∈ K_ε := by
        intro t ⟨ht0, ht1⟩
        rw [mem_euclidClosedBall3_iff_norm (le_of_lt hε_pos)]
        have hrew : (z₀ + t • (z₁ - z₀)) - c_star =
            (1 - t) • (z₀ - c_star) + t • (z₁ - c_star) := by
          ext i; simp; ring
        rw [hrew]
        refine (euclidNorm3_add_le _ _).trans ?_
        rw [euclidNorm3_smul, euclidNorm3_smul, hz₁_sub, euclidNorm3_smul, hu₀_norm,
          mul_one, abs_of_nonneg (by linarith), abs_of_pos ht0, abs_of_pos hε_pos]
        nlinarith
      have hderiv0 : HasDerivAt (d_A ∘ fun t : ℝ => z₀ + t • (z₁ - z₀))
          (euclidDot3 u₀ (z₁ - z₀)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => z₀ + t • (z₁ - z₀)) (z₁ - z₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z₁ - z₀)).const_add z₀
        have hf' : HasFDerivAt d_A (euclidDot3CLM u₀) (z₀ + (0 : ℝ) • (z₁ - z₀)) := by
          simpa [u₀, d₀, q₀] using hd_A_fderiv hz₀_U
        have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf' hlin
        rwa [euclidDot3CLM_apply] at hcomp
      have hdot_le : euclidDot3 u₀ (z₁ - z₀) ≤ 0 := by
        have hslope : Tendsto (fun t : ℝ => t⁻¹ * (d_A (z₀ + t • (z₁ - z₀)) - d_A z₀))
            (𝓝[>] (0 : ℝ)) (𝓝 (euclidDot3 u₀ (z₁ - z₀))) := by
          simpa [smul_eq_mul] using hderiv0.tendsto_slope_zero_right
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            t⁻¹ * (d_A (z₀ + t • (z₁ - z₀)) - d_A z₀) ≤ 0 := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t htball htpos
          rw [Set.mem_Ioi] at htpos
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos] at htball
          have hmax_t : d_A (z₀ + t • (z₁ - z₀)) ≤ d_A z₀ :=
            hz₀_max (hseg_K t ⟨htpos, le_of_lt htball⟩)
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt htpos))
            (sub_nonpos.mpr hmax_t)
        exact le_of_tendsto hslope hev
      have hz₀_eq_z₁ : z₀ = c_star + ε • u₀ := by
        have hdot_ge : ε ≤ euclidDot3 u₀ (z₀ - c_star) := by
          have hexp : euclidDot3 u₀ (z₁ - z₀) = ε - euclidDot3 u₀ (z₀ - c_star) := by
            have : z₁ - z₀ = ε • u₀ - (z₀ - c_star) := by dsimp [z₁]; abel
            rw [this]
            have : euclidDot3 u₀ (ε • u₀ - (z₀ - c_star)) =
                ε * euclidDot3 u₀ u₀ - euclidDot3 u₀ (z₀ - c_star) := by
              unfold euclidDot3
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
            rw [this, euclidDot3_self, hu₀_sq, mul_one]
          linarith
        have hsq0 : euclidSqFin 3 ((z₀ - c_star) - ε • u₀) ≤ 0 := by
          rw [euclidSq3_sub, euclidSq3_smul, hu₀_sq, mul_one]
          have h1 : euclidSqFin 3 (z₀ - c_star) ≤ ε ^ 2 := hz₀_K.2
          have h2 : euclidDot3 (z₀ - c_star) (ε • u₀) = ε * euclidDot3 u₀ (z₀ - c_star) := by
            unfold euclidDot3
            simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
          rw [h2]; nlinarith
        have h0_vec : (z₀ - c_star) - ε • u₀ = 0 :=
          (euclidNorm3_eq_zero_iff _).mp (by
            rw [euclidNorm3_eq_sqrt, le_antisymm hsq0 (euclidSqFin_nonneg 3 _), Real.sqrt_zero])
        have := sub_eq_zero.mp h0_vec
        calc z₀ = c_star + (z₀ - c_star) := by abel
          _ = c_star + ε • u₀ := by rw [this]
      -- Deduce `d₀ = s_star + ε`, `q₀ = p`, `u₀ = ν`, and `s_star + ε ∈ S_ray`
      have hd₀_le : d₀ ≤ s_star + ε := by
        have hlip := hd_A_lip z₀ c_star
        rw [hdc_star] at hlip
        have := (abs_le.mp hlip).2
        linarith
      have hc_sub_q₀ : c_star - q₀ = (d₀ - ε) • u₀ := by
        have hzq : z₀ - q₀ = d₀ • u₀ := by
          dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hd₀_pos), one_smul]
        have hzc : z₀ - c_star = ε • u₀ := by rw [hz₀_eq_z₁]; abel
        calc c_star - q₀ = (z₀ - q₀) - (z₀ - c_star) := by abel
          _ = d₀ • u₀ - ε • u₀ := by rw [hzq, hzc]
          _ = (d₀ - ε) • u₀ := (sub_smul d₀ ε u₀).symm
      have hd₀_sub_pos : 0 < d₀ - ε := by linarith
      have hq₀_dist : euclidNorm3 (q₀ - c_star) = d₀ - ε := by
        rw [euclidNorm3_sub_comm, hc_sub_q₀, euclidNorm3_smul, hu₀_norm, mul_one,
          abs_of_pos hd₀_sub_pos]
      have hq₀_ge : s_star ≤ d₀ - ε := by
        rw [← hq₀_dist, ← hdc_star]; exact hd_A_le c_star q₀ (hproj_mem z₀)
      have hd₀_eq : d₀ = s_star + ε := by linarith
      have hq₀_eq_p : q₀ = p := by
        have hc_U : c_star ∈ U_reach := hK_ε_sub hc_star_K
        have hproj_c : projA c_star = p := by
          symm
          refine hproj_unique hc_U p hpA ?_
          rw [hdc_star]
          have : p - c_star = -(s_star • ν) := by dsimp [c_star]; abel
          rw [this, euclidNorm3_neg, euclidNorm3_smul, hν_norm, mul_one, abs_of_pos hs_star_pos]
        rw [← hproj_c]
        refine hproj_unique hc_U q₀ (hproj_mem z₀) ?_
        rw [hq₀_dist, hdc_star]; linarith
      have hu₀_eq_ν : u₀ = ν := by
        rw [hq₀_eq_p, hd₀_eq, add_sub_cancel_right] at hc_sub_q₀
        have hc_p : c_star - p = s_star • ν := by dsimp [c_star]; abel
        rw [hc_p] at hc_sub_q₀
        calc u₀ = s_star⁻¹ • (s_star • u₀) := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs_star_pos), one_smul]
          _ = s_star⁻¹ • (s_star • ν) := by rw [← hc_sub_q₀]
          _ = ν := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs_star_pos), one_smul]
      have hz₀_ray : s_star + ε ∈ S_ray := by
        refine ⟨⟨by positivity, by linarith⟩, fun y hyA => ?_⟩
        have hz₀_pt : z₀ = p + (s_star + ε) • ν := by
          rw [hz₀_eq_z₁, hu₀_eq_ν]; dsimp [c_star]; rw [add_smul, add_assoc]
        rw [← hz₀_pt, ← hd₀_eq]
        exact hd_A_le z₀ y hyA
      have := le_csSup hS_bdd hz₀_ray
      linarith
    rw [← hs_star_eq]
    exact hs_star_ray
  -- Part 1: Equivalence & global quadratic support bound on `frontier A ∩ euclidBall3 0 (r₀ / 2)`
  have hpart1 :
      ∀ p ∈ frontier A ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3,
        euclidSqFin 3 ν = 1 →
        (ν ∈ extNormalCone3 A p ↔
          ∀ y ∈ A, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
        (ν ∈ extNormalCone3 A p →
          ∀ y ∈ A, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p)) := by
    intro p ⟨hp_fr, hp_B⟩ ν hν_sq
    have hpA : p ∈ A := by
      have : closure A = A := hA_closed.closure_eq
      rw [← this]; exact hp_fr.1
    have hν_norm : euclidNorm3 ν = 1 := by
      rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
    have hball_to_quad :
        (∀ y ∈ A, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) →
        ∀ y ∈ A, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p) := by
      intro hball y hyA
      have hb := hball y hyA
      have hrew : y - (p + R₀ • ν) = (y - p) - R₀ • ν := by abel
      rw [hrew, euclidSq3_sub, euclidSq3_smul, hν_sq, mul_one] at hb
      have hdot : euclidDot3 (y - p) (R₀ • ν) = R₀ * euclidDot3 ν (y - p) := by
        unfold euclidDot3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hdot] at hb
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * R₀)]
      linarith
    have hcone_to_ball :
        ν ∈ extNormalCone3 A p →
        ∀ y ∈ A, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν)) := by
      rintro ⟨r, C, hr_pos, hC_nn, hbd⟩
      let s₀ : ℝ := min R₀ (min (r / 3) (1 / (2 * (C + 1))))
      have hs₀_pos : 0 < s₀ := lt_min hR₀_pos (lt_min (by positivity) (by positivity))
      have hs₀_le_R₀ : s₀ ≤ R₀ := min_le_left _ _
      have hs₀_le_r3 : s₀ ≤ r / 3 := (min_le_right _ _).trans (min_le_left _ _)
      have hs₀_le_C : s₀ ≤ 1 / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hs₀_ray : ∀ y ∈ A, s₀ ≤ euclidNorm3 (y - (p + s₀ • ν)) := by
        intro y hyA
        by_cases hyr : y ∈ euclidBall3 p r
        · have h1 := hbd y ⟨hyA, hyr⟩
          have h2C : 2 * s₀ * C ≤ 1 := by
            have hCp : 0 < 2 * (C + 1) := by positivity
            have := (le_div_iff₀ hCp).mp hs₀_le_C
            nlinarith
          have hsq : s₀ ^ 2 ≤ euclidSqFin 3 (y - (p + s₀ • ν)) := by
            have hrew : y - (p + s₀ • ν) = (y - p) - s₀ • ν := by abel
            rw [hrew, euclidSq3_sub, euclidSq3_smul, hν_sq, mul_one]
            have hdot : euclidDot3 (y - p) (s₀ • ν) = s₀ * euclidDot3 ν (y - p) := by
              unfold euclidDot3
              simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
            rw [hdot]
            have hnn := euclidSqFin_nonneg 3 (y - p)
            nlinarith
          have habs := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (le_of_lt hs₀_pos), ← euclidNorm3_eq_sqrt] at habs
        · have hy_ge_r : r ≤ euclidNorm3 (y - p) := by
            by_contra hlt; push Not at hlt
            exact hyr ((mem_euclidBall3_iff_norm hr_pos).mpr hlt)
          have htri : euclidNorm3 (y - p) ≤ euclidNorm3 (y - (p + s₀ • ν)) + s₀ := by
            have hrew : y - p = (y - (p + s₀ • ν)) + s₀ • ν := by abel
            rw [hrew]
            refine (euclidNorm3_add_le _ _).trans ?_
            rw [euclidNorm3_smul, hν_norm, mul_one, abs_of_pos hs₀_pos]
          linarith
      have hR₀_ray := h_ray_propagate hpA hp_B hν_sq hs₀_pos hs₀_le_R₀ hs₀_ray
      intro y hyA
      have h1 := hR₀_ray y hyA
      have := mul_self_le_mul_self (le_of_lt hR₀_pos) h1
      rwa [← sq, ← sq, sq_euclidNorm3'] at this
    refine ⟨⟨hcone_to_ball, fun hball => ?_⟩, fun hcone => hball_to_quad (hcone_to_ball hcone)⟩
    refine ⟨1, 1 / (2 * R₀), zero_lt_one, by positivity, fun y hy => ?_⟩
    exact hball_to_quad hball y hy.1
  -- Part 2: Nonemptiness of unit exterior normal cone (Radu `(4.27)`)
  have hpart2 :
      ∀ p ∈ frontier A ∩ euclidBall3 0 (r₀ / 2),
        ∃ ν ∈ extNormalCone3 A p, euclidSqFin 3 ν = 1 := by
    intro p ⟨hp_fr, hp_B⟩
    have hpA : p ∈ A := by
      have : closure A = A := hA_closed.closure_eq
      rw [← this]; exact hp_fr.1
    have hp_norm : euclidNorm3 (p - 0) < r₀ / 2 :=
      (mem_euclidBall3_iff_norm (by positivity)).mp hp_B
    let r_p : ℝ := (r₀ / 2 - euclidNorm3 (p - 0)) / 6
    have hr_p_pos : 0 < r_p := by dsimp [r_p]; linarith
    have hex_outside : ∀ k : ℕ, ∃ x : Vec3,
        dist x p < min (R₀ / ((k : ℝ) + 4)) r_p ∧ x ∉ A := by
      intro k
      let ρ_k : ℝ := min (R₀ / ((k : ℝ) + 4)) r_p
      have hρ_pos : 0 < ρ_k := lt_min (by positivity) hr_p_pos
      by_contra hall_in
      push Not at hall_in
      have hsub : Metric.ball p ρ_k ⊆ A := fun x hx => hall_in x hx
      exact hp_fr.2 (mem_interior.mpr ⟨Metric.ball p ρ_k, hsub, Metric.isOpen_ball,
        Metric.mem_ball_self hρ_pos⟩)
    choose x_seq hx_dist hx_notA using hex_outside
    let d_seq : ℕ → ℝ := fun k => d_A (x_seq k)
    let q_seq : ℕ → Vec3 := fun k => projA (x_seq k)
    let ν_seq : ℕ → Vec3 := fun k => (d_seq k)⁻¹ • (x_seq k - q_seq k)
    have hseq_props : ∀ k : ℕ,
        euclidSqFin 3 (ν_seq k) = 1 ∧
        euclidNorm3 (q_seq k - p) ≤ 4 * min (R₀ / ((k : ℝ) + 4)) r_p ∧
        ∀ y ∈ A, R₀ ^ 2 ≤ euclidSqFin 3 (y - (q_seq k + R₀ • ν_seq k)) := by
      intro k
      let ρ_k := min (R₀ / ((k : ℝ) + 4)) r_p
      have hxp : euclidNorm3 (x_seq k - p) ≤ 2 * ρ_k := by
        have h1 := euclidNorm3_le_two_mul_norm_pi (x_seq k - p)
        have h2 := hx_dist k; rw [dist_eq_norm] at h2
        dsimp [ρ_k]; linarith
      have hdk_pos : 0 < d_seq k := hd_A_pos_of_not_mem (hx_notA k)
      have hdk_le : d_seq k ≤ euclidNorm3 (x_seq k - p) := by
        rw [euclidNorm3_sub_comm]; exact hd_A_le (x_seq k) p hpA
      have hdk_le_R₀ : d_seq k ≤ R₀ := by
        have hρ_le : ρ_k ≤ R₀ / ((k : ℝ) + 4) := min_le_left _ _
        have hk4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h4 : R₀ / ((k : ℝ) + 4) ≤ R₀ / 4 :=
          div_le_div_of_nonneg_left (le_of_lt hR₀_pos) (by positivity) hk4
        linarith
      have hνk_sq : euclidSqFin 3 (ν_seq k) = 1 := by
        dsimp [ν_seq]; rw [euclidSq3_smul]
        have h1 : euclidSqFin 3 (x_seq k - q_seq k) = (d_seq k) ^ 2 := by
          rw [← sq_euclidNorm3', euclidNorm3_sub_comm, hproj_dist (x_seq k)]
        rw [h1]; field_simp [ne_of_gt hdk_pos]
      have hqp : euclidNorm3 (q_seq k - p) ≤ 4 * ρ_k := by
        have htri := euclidNorm3_triangle (q_seq k) (x_seq k) p
        rw [hproj_dist (x_seq k)] at htri
        linarith
      have hqk_B : q_seq k ∈ euclidBall3 0 (r₀ / 2) := by
        rw [mem_euclidBall3_iff_norm (by positivity)]
        have htri := euclidNorm3_triangle (q_seq k) p 0
        have hρ_rp : ρ_k ≤ r_p := min_le_right _ _
        dsimp [r_p] at hρ_rp
        linarith
      have hqk_ray : ∀ y ∈ A, d_seq k ≤ euclidNorm3 (y - (q_seq k + d_seq k • ν_seq k)) := by
        intro y hyA
        have hpt : q_seq k + d_seq k • ν_seq k = x_seq k := by
          dsimp [ν_seq]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hdk_pos), one_smul]
          abel
        rw [hpt]; exact hd_A_le (x_seq k) y hyA
      have hR₀_ray := h_ray_propagate (hproj_mem (x_seq k)) hqk_B hνk_sq hdk_pos hdk_le_R₀ hqk_ray
      refine ⟨hνk_sq, hqp, fun y hyA => ?_⟩
      have h1 := hR₀_ray y hyA
      have := mul_self_le_mul_self (le_of_lt hR₀_pos) h1
      rwa [← sq, ← sq, sq_euclidNorm3'] at this
    have hq_tend : Tendsto q_seq atTop (𝓝 p) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * R₀ / ε)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have h1 := norm_pi_le_euclidNorm3 (q_seq k - p)
      have h2 := (hseq_props k).2.1
      have h3 : min (R₀ / ((k : ℝ) + 4)) r_p ≤ R₀ / ((k : ℝ) + 4) := min_le_left _ _
      have hk_gt : 4 * R₀ / ε < (k : ℝ) + 4 := by
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h4 : 4 * (R₀ / ((k : ℝ) + 4)) < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hk_gt
        linarith
      linarith
    have hν_in_K : ∀ k : ℕ, ν_seq k ∈ euclidClosedBall3 0 1 := by
      intro k
      refine ⟨zero_le_one, ?_⟩
      rw [sub_zero, (hseq_props k).1]; norm_num
    obtain ⟨ν, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_euclidClosedBall3 0 1).tendsto_subseq hν_in_K
    have hν_sq : euclidSqFin 3 ν = 1 := by
      have hlim1 := (continuous_euclidSqFin3.tendsto ν).comp hφ_lim
      have hfn : (euclidSqFin 3 ∘ ν_seq ∘ φ) = fun _ => (1 : ℝ) := by
        ext j; exact (hseq_props (φ j)).1
      rw [hfn] at hlim1
      exact tendsto_nhds_unique hlim1 tendsto_const_nhds
    refine ⟨ν, (hpart1 p ⟨hp_fr, hp_B⟩ ν hν_sq).1.mpr fun y hyA => ?_, hν_sq⟩
    have hq_sub : Tendsto (fun j => q_seq (φ j)) atTop (𝓝 p) :=
      hq_tend.comp hφ_mono.tendsto_atTop
    have hφ_lim' : Tendsto (fun j => ν_seq (φ j)) atTop (𝓝 ν) := hφ_lim
    have harg_lim : Tendsto (fun j => y - (q_seq (φ j) + R₀ • ν_seq (φ j)))
        atTop (𝓝 (y - (p + R₀ • ν))) :=
      tendsto_const_nhds.sub (hq_sub.add (hφ_lim'.const_smul R₀))
    have hlim_y : Tendsto (fun j => euclidSqFin 3 (y - (q_seq (φ j) + R₀ • ν_seq (φ j))))
        atTop (𝓝 (euclidSqFin 3 (y - (p + R₀ • ν)))) :=
      (continuous_euclidSqFin3.tendsto (y - (p + R₀ • ν))).comp harg_lim
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_y
      (Eventually.of_forall fun j => (hseq_props (φ j)).2.2 y hyA)
  -- Part 3: Sequential closedness of `extNormalCone3 A`
  refine ⟨hpart1, hpart2, ?_⟩
  intro p hp p_seq α_seq α hseq hp_lim hα_lim
  by_cases hα0 : α = 0
  · subst hα0; exact zero_mem_extNormalCone3 A p
  · have hα_pos : 0 < euclidNorm3 α :=
      lt_of_le_of_ne (euclidNorm3_nonneg α) fun h => hα0 ((euclidNorm3_eq_zero_iff α).mp h.symm)
    have hnorm_lim : Tendsto (fun k => euclidNorm3 (α_seq k)) atTop (𝓝 (euclidNorm3 α)) :=
      (continuous_euclidNorm3.tendsto α).comp hα_lim
    have hev_pos : ∀ᶠ k in atTop, 0 < euclidNorm3 (α_seq k) :=
      hnorm_lim.eventually (lt_mem_nhds hα_pos)
    refine ⟨1, euclidNorm3 α / (2 * R₀), zero_lt_one, by positivity, fun y ⟨hyA, _⟩ => ?_⟩
    have hev_bd : ∀ᶠ k in atTop,
        euclidDot3 (α_seq k) (y - p_seq k) ≤
          (euclidNorm3 (α_seq k) / (2 * R₀)) * euclidSqFin 3 (y - p_seq k) := by
      filter_upwards [hev_pos] with k hk_pos
      let ν_k : Vec3 := (euclidNorm3 (α_seq k))⁻¹ • α_seq k
      have hνk_sq : euclidSqFin 3 ν_k = 1 := by
        dsimp [ν_k]; rw [euclidSq3_smul, ← sq_euclidNorm3']
        field_simp [ne_of_gt hk_pos]
      have hνk_cone : ν_k ∈ extNormalCone3 A (p_seq k) :=
        extNormalCone3_smul (hseq k).2 (inv_nonneg.mpr (le_of_lt hk_pos))
      have hbd_ν := (hpart1 (p_seq k) (hseq k).1 ν_k hνk_sq).2 hνk_cone y hyA
      have hmul := mul_le_mul_of_nonneg_left hbd_ν (le_of_lt hk_pos)
      have hlhs : euclidNorm3 (α_seq k) * euclidDot3 ν_k (y - p_seq k) =
          euclidDot3 (α_seq k) (y - p_seq k) := by
        dsimp [ν_k]; unfold euclidDot3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        field_simp [ne_of_gt hk_pos]
      rw [hlhs] at hmul
      calc euclidDot3 (α_seq k) (y - p_seq k)
          ≤ euclidNorm3 (α_seq k) * ((1 / (2 * R₀)) * euclidSqFin 3 (y - p_seq k)) := hmul
        _ = (euclidNorm3 (α_seq k) / (2 * R₀)) * euclidSqFin 3 (y - p_seq k) := by ring
    have hlhs_lim : Tendsto (fun k => euclidDot3 (α_seq k) (y - p_seq k))
        atTop (𝓝 (euclidDot3 α (y - p))) := by
      unfold euclidDot3
      exact tendsto_finsetSum _ fun i _ =>
        ((continuous_apply i).tendsto α |>.comp hα_lim).mul
          (tendsto_const_nhds.sub ((continuous_apply i).tendsto p |>.comp hp_lim))
    have hrhs_lim : Tendsto
        (fun k => (euclidNorm3 (α_seq k) / (2 * R₀)) * euclidSqFin 3 (y - p_seq k))
        atTop (𝓝 ((euclidNorm3 α / (2 * R₀)) * euclidSqFin 3 (y - p))) := by
      have hc_sq : Continuous (fun z : Vec3 => euclidSqFin 3 (y - z)) :=
        continuous_euclidSqFin3.comp (continuous_const.sub continuous_id)
      exact (hnorm_lim.div_const (2 * R₀)).mul ((hc_sq.tendsto p).comp hp_lim)
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev_bd

/-! ### 2B. `h(q₀)`-orthonormal frames, short 3D geodesic BVP, and Radu Lemma 4.3 -/

lemma abs_sub_le_of_hasDerivAt_uIcc
    {f f' : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ uIcc a b, |f' t| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  have hconv : Convex ℝ (uIcc a b) := convex_uIcc a b
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using hbd t ht)
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

lemma taylor2_rem_le_of_hasDerivAt_uIcc
    {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ uIcc a b, HasDerivAt f' (f'' t) t)
    (hbd : ∀ t ∈ uIcc a b, |f'' t| ≤ M) :
    |f b - (f a + (b - a) * f' a)| ≤ M * (b - a) ^ 2 := by
  let g : ℝ → ℝ := fun t => f t + (b - t) * f' t
  have hg_hd : ∀ t ∈ uIcc a b, HasDerivAt g ((b - t) * f'' t) t := by
    intro t ht
    have hbt : HasDerivAt (fun s : ℝ => b - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id' t).const_sub b
    have h1 := (hf t ht).add (hbt.fun_mul (hf' t ht))
    exact h1.congr_deriv (by ring)
  have hg_bd : ∀ t ∈ uIcc a b, |(b - t) * f'' t| ≤ (M * |b - a|) := by
    intro t ht
    rw [abs_mul, mul_comm]
    have hbt_le : |b - t| ≤ |b - a| := by
      rcases ht with ⟨ht1, ht2⟩
      rw [abs_le]
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab] at ht1; rw [max_eq_right hab] at ht2
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]; constructor <;> linarith
      · rw [min_eq_right hba] at ht1; rw [max_eq_left hba] at ht2
        rw [abs_of_nonpos (sub_nonpos.mpr hba)]; constructor <;> linarith
    exact mul_le_mul (hbd t ht) hbt_le (abs_nonneg _) hM
  have h1 := abs_sub_le_of_hasDerivAt_uIcc hg_hd hg_bd
  have hgeq : g b - g a = f b - (f a + (b - a) * f' a) := by dsimp [g]; ring
  have hrhs : (M * |b - a|) * |b - a| = M * (b - a) ^ 2 := by
    rw [mul_assoc, ← sq, sq_abs]
  rwa [hgeq, hrhs] at h1

lemma gronwall_le_exp_of_hasDerivAt_uIcc
    {f f' : ℝ → ℝ} {t₀ t₁ K : ℝ}
    (_hf_nn : ∀ t ∈ uIcc t₀ t₁, 0 ≤ f t)
    (hf_hd : ∀ t ∈ uIcc t₀ t₁, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ uIcc t₀ t₁, |f' t| ≤ K * f t) :
    f t₁ ≤ Real.exp (K * |t₁ - t₀|) * f t₀ := by
  rcases le_total t₀ t₁ with hle | hge
  · have hu : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le hle
    let φ : ℝ → ℝ := fun t => Real.exp (-K * (t - t₀)) * f t
    let dφ : ℝ → ℝ := fun t => Real.exp (-K * (t - t₀)) * (f' t - K * f t)
    have hφ_hd : ∀ t ∈ Icc t₀ t₁, HasDerivAt φ (dφ t) t := by
      intro t ht; rw [← hu] at ht
      have hlin : HasDerivAt (fun s : ℝ => -K * (s - t₀)) (-K) t := by
        simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul (-K)
      exact (hlin.exp.fun_mul (hf_hd t ht)).congr_deriv (by dsimp [dφ]; ring)
    have hφ_cont : ContinuousOn φ (Icc t₀ t₁) :=
      fun t ht => (hφ_hd t ht).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ (interior (Icc t₀ t₁)) :=
      fun t ht => (hφ_hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hφ_np : ∀ t ∈ interior (Icc t₀ t₁), deriv φ t ≤ 0 := by
      intro t ht
      have ht_cc : t ∈ Icc t₀ t₁ := interior_subset ht
      rw [(hφ_hd t ht_cc).deriv]; dsimp [dφ]
      rw [← hu] at ht_cc
      have h1 : f' t ≤ K * f t := (le_abs_self _).trans (hbd t ht_cc)
      have hexp_pos : 0 < Real.exp (-K * (t - t₀)) := Real.exp_pos _
      nlinarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hφ_cont hφ_diff hφ_np
    have hcmp := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp [φ] at hcmp
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hcmp
    have hmul := mul_le_mul_of_nonneg_left hcmp (Real.exp_pos (K * (t₁ - t₀))).le
    have hexp_canc : Real.exp (K * (t₁ - t₀)) * (Real.exp (-K * (t₁ - t₀)) * f t₁) = f t₁ := by
      rw [← mul_assoc, ← Real.exp_add]
      have : K * (t₁ - t₀) + -K * (t₁ - t₀) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hexp_canc, ← abs_of_nonneg (sub_nonneg.mpr hle)] at hmul
    exact hmul
  · have hu : uIcc t₀ t₁ = Icc t₁ t₀ := uIcc_of_ge hge
    let φ : ℝ → ℝ := fun t => Real.exp (K * (t - t₀)) * f t
    let dφ : ℝ → ℝ := fun t => Real.exp (K * (t - t₀)) * (f' t + K * f t)
    have hφ_hd : ∀ t ∈ Icc t₁ t₀, HasDerivAt φ (dφ t) t := by
      intro t ht; rw [← hu] at ht
      have hlin : HasDerivAt (fun s : ℝ => K * (s - t₀)) K t := by
        simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul K
      exact (hlin.exp.fun_mul (hf_hd t ht)).congr_deriv (by dsimp [dφ]; ring)
    have hφ_cont : ContinuousOn φ (Icc t₁ t₀) :=
      fun t ht => (hφ_hd t ht).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ (interior (Icc t₁ t₀)) :=
      fun t ht => (hφ_hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hφ_nn : ∀ t ∈ interior (Icc t₁ t₀), 0 ≤ deriv φ t := by
      intro t ht
      have ht_cc : t ∈ Icc t₁ t₀ := interior_subset ht
      rw [(hφ_hd t ht_cc).deriv]; dsimp [dφ]
      rw [← hu] at ht_cc
      have h1 : -(K * f t) ≤ f' t := (abs_le.mp (hbd t ht_cc)).1
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₀) hφ_cont hφ_diff hφ_nn
    have hcmp := hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    dsimp [φ] at hcmp
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hcmp
    have hmul := mul_le_mul_of_nonneg_left hcmp (Real.exp_pos (K * (t₀ - t₁))).le
    have hexp_canc : Real.exp (K * (t₀ - t₁)) * (Real.exp (K * (t₁ - t₀)) * f t₁) = f t₁ := by
      rw [← mul_assoc, ← Real.exp_add]
      have : K * (t₀ - t₁) + K * (t₁ - t₀) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have habs : t₀ - t₁ = |t₁ - t₀| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hge)]; ring
    rw [hexp_canc, habs] at hmul
    exact hmul

/-- Every 3D Lorentzian matrix `M` of signature `(-, +, +)` admits an invertible frame matrix `L`
such that `Lᵀ M L = diag(-1, 1, 1)`. -/
lemma exists_lorentzian3_orthonormal_frame
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsLorentzianMatrix3 M) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ,
      IsUnit L.det ∧
      L.transpose * M * L = Matrix.diagonal ![-1, 1, 1] := by
  obtain ⟨e₀, he₀_norm, he₀_orth_pos⟩ := hM.timelike_split
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  have hM_symm : ∀ i j : Fin 3, M i j = M j i := fun i j => by
    have := congr_fun (congr_fun hM.symm j) i
    simpa [Matrix.transpose_apply] using this
  have hbilin_dot : ∀ u v : Vec3, bilinForm3 M u v = euclidDot3 (M.mulVec u) v := by
    intro u v
    unfold bilinForm3 euclidDot3 Matrix.mulVec dotProduct
    simp only [Fin.sum_univ_three]
    rw [hM_symm 0 1, hM_symm 0 2, hM_symm 1 2]
    ring
  let a : Vec3 := M.mulVec e₀
  have ha_ne : a ≠ 0 := by
    intro ha0
    have : quadForm3 M e₀ = 0 := by
      unfold quadForm3; rw [hbilin_dot, show M.mulVec e₀ = a from rfl, ha0]
      unfold euclidDot3; simp
    linarith
  -- Construct `w₁ ≠ 0` with `euclidDot3 a w₁ = 0`
  let w₁ : Vec3 :=
    if a 0 ≠ 0 ∨ a 1 ≠ 0 then ![-a 1, a 0, 0] else ![0, -a 2, a 1]
  have hw₁_ne : w₁ ≠ 0 := by
    by_cases h01 : a 0 ≠ 0 ∨ a 1 ≠ 0
    · have hw_eq : w₁ = ![-a 1, a 0, 0] := by simp [w₁, h01]
      intro hw0
      rw [hw_eq] at hw0
      have h1 : (-a 1 : ℝ) = 0 := congr_fun hw0 0
      have h2 : a 0 = 0 := congr_fun hw0 1
      rcases h01 with h0 | h1'
      · exact h0 h2
      · exact h1' (neg_eq_zero.mp h1)
    · have hw_eq : w₁ = ![0, -a 2, a 1] := by simp [w₁, h01]
      push Not at h01
      have ha2 : a 2 ≠ 0 := by
        intro ha20; apply ha_ne
        ext i; fin_cases i
        · exact h01.1
        · exact h01.2
        · exact ha20
      intro hw0
      rw [hw_eq] at hw0
      exact ha2 (neg_eq_zero.mp (congr_fun hw0 1))
  have hw₁_orth : bilinForm3 M e₀ w₁ = 0 := by
    rw [hbilin_dot]; change euclidDot3 a w₁ = 0
    by_cases h01 : a 0 ≠ 0 ∨ a 1 ≠ 0
    · have hw_eq : w₁ = ![-a 1, a 0, 0] := by simp [w₁, h01]
      rw [hw_eq]; unfold euclidDot3; simp [Fin.sum_univ_three]; ring
    · have hw_eq : w₁ = ![0, -a 2, a 1] := by simp [w₁, h01]
      rw [hw_eq]; unfold euclidDot3; simp [Fin.sum_univ_three]; ring
  have hw₁_qpos : 0 < quadForm3 M w₁ := he₀_orth_pos w₁ hw₁_orth hw₁_ne
  let s₁ : ℝ := Real.sqrt (quadForm3 M w₁)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hw₁_qpos
  let e₁ : Vec3 := s₁⁻¹ • w₁
  have he₁_orth0 : bilinForm3 M e₀ e₁ = 0 := by
    dsimp [e₁]; unfold bilinForm3
    have : (∑ i : Fin 3, ∑ j : Fin 3, e₀ i * M i j * (s₁⁻¹ * w₁ j)) =
        s₁⁻¹ * bilinForm3 M e₀ w₁ := by
      unfold bilinForm3; simp only [Fin.sum_univ_three]; ring
    change (∑ i : Fin 3, ∑ j : Fin 3, e₀ i * M i j * (s₁⁻¹ * w₁ j)) = 0
    rw [this, hw₁_orth, mul_zero]
  have he₁_norm : quadForm3 M e₁ = 1 := by
    dsimp [e₁]; unfold quadForm3 bilinForm3
    have : (∑ i : Fin 3, ∑ j : Fin 3, (s₁⁻¹ * w₁ i) * M i j * (s₁⁻¹ * w₁ j)) =
        (s₁⁻¹) ^ 2 * quadForm3 M w₁ := by
      unfold quadForm3 bilinForm3; simp only [Fin.sum_univ_three]; ring
    change (∑ i : Fin 3, ∑ j : Fin 3, (s₁⁻¹ * w₁ i) * M i j * (s₁⁻¹ * w₁ j)) = 1
    rw [this]
    have hs12 : s₁ ^ 2 = quadForm3 M w₁ := Real.sq_sqrt (le_of_lt hw₁_qpos)
    rw [← hs12]; field_simp [ne_of_gt hs₁_pos]
  -- Cross product `w₂ = (M e₀) × (M e₁)`
  let b : Vec3 := M.mulVec e₁
  let w₂ : Vec3 := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  have hw₂_orth0 : bilinForm3 M e₀ w₂ = 0 := by
    rw [hbilin_dot]; change euclidDot3 a w₂ = 0
    dsimp [w₂]; unfold euclidDot3; simp [Fin.sum_univ_three]; ring
  have hw₂_orth1 : bilinForm3 M e₁ w₂ = 0 := by
    rw [hbilin_dot]; change euclidDot3 b w₂ = 0
    dsimp [w₂]; unfold euclidDot3; simp [Fin.sum_univ_three]; ring
  have hw₂_ne : w₂ ≠ 0 := by
    intro hw20
    have hsq_w2 : euclidSqFin 3 w₂ = 0 := by
      rw [hw20]; unfold euclidSqFin; simp
    have hlag : euclidSqFin 3 a * euclidSqFin 3 b - (euclidDot3 a b) ^ 2 = euclidSqFin 3 w₂ := by
      have hw0' : w₂ 0 = a 1 * b 2 - a 2 * b 1 := rfl
      have hw1' : w₂ 1 = a 2 * b 0 - a 0 * b 2 := rfl
      have hw2' : w₂ 2 = a 0 * b 1 - a 1 * b 0 := rfl
      unfold euclidSqFin euclidDot3
      simp only [Fin.sum_univ_three, hw0', hw1', hw2']
      ring
    rw [hsq_w2] at hlag
    have ha_sq_pos : 0 < euclidSqFin 3 a := by
      by_contra hle; push Not at hle
      exact ha_ne ((euclidNorm3_eq_zero_iff a).mp (by
        rw [euclidNorm3_eq_sqrt, le_antisymm hle (euclidSqFin_nonneg 3 a), Real.sqrt_zero]))
    let c : ℝ := euclidDot3 a b / euclidSqFin 3 a
    have hba_zero : euclidSqFin 3 (b - c • a) = 0 := by
      rw [euclidSq3_sub, euclidSq3_smul, show euclidDot3 b (c • a) = c * euclidDot3 a b from by
        unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring]
      dsimp [c]
      field_simp [ne_of_gt ha_sq_pos]
      nlinarith
    have hba_eq : b - c • a = 0 := (euclidNorm3_eq_zero_iff _).mp (by
      rw [euclidNorm3_eq_sqrt, hba_zero, Real.sqrt_zero])
    have hM_diff : M.mulVec (e₁ - c • e₀) = 0 := by
      ext i
      have hi := congr_fun hba_eq i
      dsimp [b, a] at hi
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, Fin.sum_univ_three] at hi ⊢
      linarith
    have he_diff : e₁ - c • e₀ = 0 := by
      have := congr_arg M⁻¹.mulVec hM_diff
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    have he₁_eq : e₁ = c • e₀ := sub_eq_zero.mp he_diff
    have hq1 : quadForm3 M e₁ = c ^ 2 * quadForm3 M e₀ := by
      rw [he₁_eq]; unfold quadForm3 bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [he₁_norm, he₀_norm] at hq1
    nlinarith [sq_nonneg c]
  have hw₂_qpos : 0 < quadForm3 M w₂ := he₀_orth_pos w₂ hw₂_orth0 hw₂_ne
  let s₂ : ℝ := Real.sqrt (quadForm3 M w₂)
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hw₂_qpos
  let e₂ : Vec3 := s₂⁻¹ • w₂
  have he₂_orth0 : bilinForm3 M e₀ e₂ = 0 := by
    dsimp [e₂]; unfold bilinForm3
    have : (∑ i : Fin 3, ∑ j : Fin 3, e₀ i * M i j * (s₂⁻¹ * w₂ j)) =
        s₂⁻¹ * bilinForm3 M e₀ w₂ := by
      unfold bilinForm3; simp only [Fin.sum_univ_three]; ring
    change (∑ i : Fin 3, ∑ j : Fin 3, e₀ i * M i j * (s₂⁻¹ * w₂ j)) = 0
    rw [this, hw₂_orth0, mul_zero]
  have he₂_orth1 : bilinForm3 M e₁ e₂ = 0 := by
    dsimp [e₂]; unfold bilinForm3
    have : (∑ i : Fin 3, ∑ j : Fin 3, e₁ i * M i j * (s₂⁻¹ * w₂ j)) =
        s₂⁻¹ * bilinForm3 M e₁ w₂ := by
      unfold bilinForm3; simp only [Fin.sum_univ_three]; ring
    change (∑ i : Fin 3, ∑ j : Fin 3, e₁ i * M i j * (s₂⁻¹ * w₂ j)) = 0
    rw [this, hw₂_orth1, mul_zero]
  have he₂_norm : quadForm3 M e₂ = 1 := by
    dsimp [e₂]; unfold quadForm3 bilinForm3
    have : (∑ i : Fin 3, ∑ j : Fin 3, (s₂⁻¹ * w₂ i) * M i j * (s₂⁻¹ * w₂ j)) =
        (s₂⁻¹) ^ 2 * quadForm3 M w₂ := by
      unfold quadForm3 bilinForm3; simp only [Fin.sum_univ_three]; ring
    change (∑ i : Fin 3, ∑ j : Fin 3, (s₂⁻¹ * w₂ i) * M i j * (s₂⁻¹ * w₂ j)) = 1
    rw [this]
    have hs22 : s₂ ^ 2 = quadForm3 M w₂ := Real.sq_sqrt (le_of_lt hw₂_qpos)
    rw [← hs22]; field_simp [ne_of_gt hs₂_pos]
  let cols : Fin 3 → Vec3 := ![e₀, e₁, e₂]
  let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => cols j i
  have hbilin_symm : ∀ u v : Vec3, bilinForm3 M u v = bilinForm3 M v u := by
    intro u v; unfold bilinForm3
    simp only [Fin.sum_univ_three]
    rw [hM_symm 0 1, hM_symm 0 2, hM_symm 1 2]; ring
  have hLML : L.transpose * M * L = Matrix.diagonal ![-1, 1, 1] := by
    ext a_idx b_idx
    have hlhs : (L.transpose * M * L) a_idx b_idx = bilinForm3 M (cols a_idx) (cols b_idx) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, L, Matrix.of_apply, bilinForm3,
        Fin.sum_univ_three]
      ring
    rw [hlhs]
    fin_cases a_idx <;> fin_cases b_idx <;>
      simp only [cols, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte]
    · exact he₀_norm
    · exact he₁_orth0
    · exact he₂_orth0
    · rw [hbilin_symm]; exact he₁_orth0
    · exact he₁_norm
    · exact he₂_orth1
    · rw [hbilin_symm]; exact he₂_orth0
    · rw [hbilin_symm]; exact he₂_orth1
    · exact he₂_norm
  have hL_det : IsUnit L.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hdet_eq := congr_arg Matrix.det hLML
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
      Matrix.det_diagonal] at hdet_eq
    simp [Fin.prod_univ_three] at hdet_eq
  exact ⟨L, hL_det, hLML⟩

lemma pderiv3_metric3_eq_christoffel_sum
    {U_x : Set Vec3} (hU_x : IsOpen U_x) {h_L : Sym2Field3}
    (hh_symm : ∀ x ∈ U_x, (h_L x).IsSymm)
    (hh_det : ∀ x ∈ U_x, IsUnit (h_L x).det)
    {q : Vec3} (hq : q ∈ U_x) (u a b : Fin 3) :
    pderiv3 u (fun y => h_L y a b) q =
      ∑ s : Fin 3, (christoffel3 h_L q s u a * h_L q s b + christoffel3 h_L q s u b * h_L q a s) := by
  have hu : IsUnit (h_L q).det := hh_det q hq
  have hsym : ∀ i j : Fin 3, h_L q i j = h_L q j i := fun i j => by
    have := congr_fun (congr_fun (hh_symm q hq) j) i
    simpa [Matrix.transpose_apply] using this
  have hH_mul_inv : ∀ i j : Fin 3,
      (∑ s : Fin 3, h_L q i s * (h_L q)⁻¹ s j) = if i = j then 1 else 0 := fun i j => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h_L q) hu) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hlow : ∀ m i j : Fin 3,
      (∑ s : Fin 3, h_L q m s * christoffel3 h_L q s i j) =
        (1 / 2 : ℝ) *
          (pderiv3 i (fun y => h_L y j m) q +
           pderiv3 j (fun y => h_L y i m) q -
           pderiv3 m (fun y => h_L y i j) q) := by
    intro m i j
    unfold christoffel3
    have hrw :
        (∑ s : Fin 3, h_L q m s *
          ((1 / 2 : ℝ) * ∑ r : Fin 3, (h_L q)⁻¹ s r *
            (pderiv3 i (fun y => h_L y j r) q +
             pderiv3 j (fun y => h_L y i r) q -
             pderiv3 r (fun y => h_L y i j) q))) =
        (1 / 2 : ℝ) * ∑ r : Fin 3, (∑ s : Fin 3, h_L q m s * (h_L q)⁻¹ s r) *
          (pderiv3 i (fun y => h_L y j r) q +
           pderiv3 j (fun y => h_L y i r) q -
           pderiv3 r (fun y => h_L y i j) q) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hrw]; simp [hH_mul_inv]
  have hp_sym : ∀ m i j : Fin 3,
      pderiv3 m (fun y => h_L y j i) q = pderiv3 m (fun y => h_L y i j) q := by
    intro m i j
    refine pderiv3_eq_of_eventuallyEq ?_ m
    filter_upwards [hU_x.mem_nhds hq] with y hy
    have := congr_fun (congr_fun (hh_symm y hy) i) j
    simpa [Matrix.transpose_apply] using this
  have hrhs :
      (∑ s : Fin 3, (christoffel3 h_L q s u a * h_L q s b + christoffel3 h_L q s u b * h_L q a s)) =
        (∑ s : Fin 3, h_L q b s * christoffel3 h_L q s u a) +
        (∑ s : Fin 3, h_L q a s * christoffel3 h_L q s u b) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_; rw [hsym s b, mul_comm]
    · refine Finset.sum_congr rfl fun s _ => ?_; rw [mul_comm]
  rw [hrhs, hlow b u a, hlow a u b, hp_sym b a u, hp_sym a b u, hp_sym u b a]
  ring

/-- **Short 3D Geodesic Boundary-Value Problem** for any smooth nondegenerate symmetric `(0, 2)`
metric `h_L` on an open neighborhood `U_x` of `0 ∈ ℝ³`: for small `r_bvp > 0`, every pair of
endpoints `x₀, x₁ ∈ euclidBall3 0 r_bvp` is joined by a smooth `h_L`-geodesic `γ x₀ x₁` on
`(-1/4, 5/4)` with continuous initial velocity `(x₀, x₁) ↦ V x₀ x₁ 0`, constant `h_L`-norm, and
quadratic chord/midpoint estimates `O(|x₁ - x₀|²)`. -/
theorem exists_short_metric3_geodesic_bvp
    {U_x : Set Vec3} (hU_x : IsOpen U_x) (h0_U : (0 : Vec3) ∈ U_x)
    {h_L : Sym2Field3}
    (hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h_L x i j) U_x)
    (hh_symm : ∀ x ∈ U_x, (h_L x).IsSymm)
    (hh_det : ∀ x ∈ U_x, IsUnit (h_L x).det) :
    ∃ (r_bvp C_bvp : ℝ) (γ V A_raw : Vec3 → Vec3 → ℝ → Vec3),
      0 < r_bvp ∧ 1 ≤ C_bvp ∧
      euclidClosedBall3 0 (9 * r_bvp) ⊆ U_x ∧
      ContinuousOn (fun p : Vec3 × Vec3 => V p.1 p.2 0)
        (euclidBall3 0 r_bvp ×ˢ euclidBall3 0 r_bvp) ∧
      ∀ x₀ ∈ euclidBall3 0 r_bvp, ∀ x₁ ∈ euclidBall3 0 r_bvp,
        ContDiffOn ℝ (⊤ : ℕ∞) (γ x₀ x₁) (Ioo (-1 / 4 : ℝ) (5 / 4)) ∧
        (∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), γ x₀ x₁ s ∈ euclidBall3 0 (9 * r_bvp)) ∧
        γ x₀ x₁ 0 = x₀ ∧
        γ x₀ x₁ 1 = x₁ ∧
        (∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ i : Fin 3,
          HasDerivAt (fun r => γ x₀ x₁ r i) (V x₀ x₁ s i) s) ∧
        (∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ i : Fin 3,
          HasDerivAt (fun r => V x₀ x₁ r i) (A_raw x₀ x₁ s i) s) ∧
        (∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ k : Fin 3,
          A_raw x₀ x₁ s k +
            ∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 h_L (γ x₀ x₁ s) k i j * V x₀ x₁ s i * V x₀ x₁ s j = 0) ∧
        (∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
          quadForm3 (h_L (γ x₀ x₁ s)) (V x₀ x₁ s) = quadForm3 (h_L x₀) (V x₀ x₁ 0)) ∧
        (∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4),
          euclidNorm3 (V x₀ x₁ s - (x₁ - x₀)) ≤ C_bvp * euclidSqFin 3 (x₁ - x₀)) ∧
        euclidNorm3 (γ x₀ x₁ (1 / 2) - (1 / 2 : ℝ) • (x₀ + x₁)) ≤
          C_bvp * euclidSqFin 3 (x₁ - x₀) ∧
        (∫ s in (0 : ℝ)..1, Real.sqrt (euclidSqFin 3 (V x₀ x₁ s))) ≤
          C_bvp * euclidNorm3 (x₁ - x₀) := by
  -- Pick a small closed Euclidean ball `K_x = euclidClosedBall3 0 r_K ⊆ U_x`
  obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hU_x 0 h0_U
  let r_K : ℝ := r_U / 2
  have hr_K_pos : 0 < r_K := half_pos hr_U
  have hK_x_sub : euclidClosedBall3 0 r_K ⊆ U_x := by
    intro x hx
    apply hball_U
    rw [mem_ball, dist_eq_norm, sub_zero]
    have h1 := norm_pi_le_euclidNorm3 x
    have h2 : euclidNorm3 x ≤ r_K := by
      simpa using (mem_euclidClosedBall3_iff_norm hr_K_pos.le).mp hx
    dsimp [r_K] at h2; linarith
  have hB_K_sub : euclidBall3 0 r_K ⊆ U_x := fun x hx =>
    hK_x_sub ((mem_euclidClosedBall3_iff_norm hr_K_pos.le).mpr
      ((mem_euclidBall3_iff_norm hr_K_pos).mp hx).le)
  have hΓ_cd : ∀ k i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel3 h_L x k i j) U_x :=
    fun k i j => contDiffOn_christoffel3 hU_x hh_cd
      (fun q hq => isUnit_iff_ne_zero.mp (hh_det q hq)) k i j
  -- Bound `|christoffel3 h_L x k i j| ≤ M_Γ` on `euclidClosedBall3 0 r_K`
  have hΓ_sum_cont : ContinuousOn
      (fun x => ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, |christoffel3 h_L x k i j|)
      (euclidClosedBall3 0 r_K) :=
    continuousOn_finsetSum univ fun k _ =>
      continuousOn_finsetSum univ fun i _ =>
        continuousOn_finsetSum univ fun j _ =>
          continuous_abs.comp_continuousOn ((hΓ_cd k i j).continuousOn.mono hK_x_sub)
  have h0_K : (0 : Vec3) ∈ euclidClosedBall3 0 r_K :=
    (mem_euclidClosedBall3_iff_norm hr_K_pos.le).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hr_K_pos.le)
  obtain ⟨x_Γ, _, hxΓ_max⟩ :=
    (isCompact_euclidClosedBall3 0 r_K).exists_isMaxOn ⟨0, h0_K⟩ hΓ_sum_cont
  obtain ⟨M_Γ, hM_Γ_pos, hΓ_bdd⟩ :
      ∃ M_Γ : ℝ, 1 ≤ M_Γ ∧
        ∀ x ∈ euclidClosedBall3 0 r_K, ∀ k i j : Fin 3, |christoffel3 h_L x k i j| ≤ M_Γ := by
    refine ⟨(∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, |christoffel3 h_L x_Γ k i j|) + 1, ?_, ?_⟩
    · have : 0 ≤ ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, |christoffel3 h_L x_Γ k i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _
      linarith
    · intro x hx k i j
      have h1 : |christoffel3 h_L x k i j| ≤ ∑ c : Fin 3, |christoffel3 h_L x k i c| :=
        Finset.single_le_sum (f := fun c : Fin 3 => |christoffel3 h_L x k i c|)
          (fun _ _ => abs_nonneg _) (mem_univ j)
      have h2 : (∑ c : Fin 3, |christoffel3 h_L x k i c|) ≤
          ∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h_L x k b c| :=
        Finset.single_le_sum (f := fun b : Fin 3 => ∑ c : Fin 3, |christoffel3 h_L x k b c|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
      have h3 : (∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h_L x k b c|) ≤
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h_L x a b c| :=
        Finset.single_le_sum
          (f := fun a : Fin 3 => ∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h_L x a b c|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (mem_univ k)
      have h4 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h_L x a b c|) ≤
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, |christoffel3 h_L x_Γ a b c| := hxΓ_max hx
      linarith
  -- Geodesic ODE flow on `Ω_geo = euclidBall3 0 r_K ×ˢ univ` around `(0, 0)`
  let Ω_geo : Set (Vec3 × Vec3) := euclidBall3 0 r_K ×ˢ (univ : Set Vec3)
  have hΩ_geo_open : IsOpen Ω_geo := (isOpen_euclidBall3 0 r_K).prod isOpen_univ
  let F_geo : Vec3 × Vec3 → Vec3 × Vec3 := fun p =>
    (p.2, fun k => - ∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h_L p.1 k i j * p.2 i * p.2 j)
  have hF_geo_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_geo Ω_geo := by
    refine contDiff_snd.contDiffOn.prodMk (contDiffOn_pi.mpr fun k => ?_)
    refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).neg
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec3 => christoffel3 h_L p.1 k i j) Ω_geo :=
      ((hΓ_cd k i j).mono hB_K_sub).comp contDiff_fst.contDiffOn (fun p hp => hp.1)
    have hv1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec3 => p.2 i) Ω_geo :=
      ((coordCLM3 i).contDiff.comp contDiff_snd).contDiffOn
    have hv2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec3 => p.2 j) Ω_geo :=
      ((coordCLM3 j).contDiff.comp contDiff_snd).contDiffOn
    exact (hc.mul hv1).mul hv2
  obtain ⟨r_fl, ε_fl, ψ, hr_fl, hε_fl, hball_Ω, hψ_cd, hψ0, hψ_ode⟩ :=
    exists_smooth_ode_flow hΩ_geo_open hF_geo_cd (0, 0) ⟨mem_euclidBall3_self 0 hr_K_pos, trivial⟩
  -- Rescale time by `τ₀ = (1/2) * ε_fl` so `s ∈ [-3/8, 11/8]` maps into `(-ε_fl, ε_fl)`
  let τ₀ : ℝ := (1 / 2 : ℝ) * ε_fl
  have hτ₀_pos : 0 < τ₀ := by positivity
  let r_src : ℝ := min (min r_fl (τ₀ * r_fl)) 1
  have hr_src_pos : 0 < r_src := lt_min (lt_min hr_fl (by positivity)) zero_lt_one
  let U_src : Set (Vec3 × Vec3) := ball (0, 0) r_src
  have hscale_in_ball : ∀ p ∈ U_src, (p.1, τ₀⁻¹ • p.2) ∈ ball ((0 : Vec3), (0 : Vec3)) r_fl := by
    intro p hp
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right] at hp ⊢
    have hp1 : ‖p.1‖ < r_fl :=
      lt_of_le_of_lt (le_max_left _ _) (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : ‖p.2‖ < τ₀ * r_fl :=
      lt_of_le_of_lt (le_max_right _ _) (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hp2' : ‖τ₀⁻¹ • p.2‖ < r_fl := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ₀_pos)]
      exact (inv_mul_lt_iff₀ hτ₀_pos).mpr hp2
    exact max_lt hp1 hp2'
  have hs_in_Ioo_wide : ∀ s ∈ Ioo (-3 / 8 : ℝ) (11 / 8), τ₀ * s ∈ Ioo (-ε_fl) ε_fl := by
    intro s ⟨hs1, hs2⟩
    dsimp [τ₀]; constructor <;> nlinarith
  have hs_in_Ioo : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), τ₀ * s ∈ Ioo (-ε_fl) ε_fl := fun s hs =>
    hs_in_Ioo_wide s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let exp_pos : (Vec3 × Vec3) → ℝ → Vec3 := fun p s => (ψ (p.1, τ₀⁻¹ • p.2) (τ₀ * s)).1
  let exp_vel : (Vec3 × Vec3) → ℝ → Vec3 := fun p s => τ₀ • (ψ (p.1, τ₀⁻¹ • p.2) (τ₀ * s)).2
  let exp_acc : (Vec3 × Vec3) → ℝ → Vec3 := fun p s k =>
    - ∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 h_L (exp_pos p s) k i j * exp_vel p s i * exp_vel p s j
  -- ODE & conservation of `quadForm3` for `(exp_pos p, exp_vel p)` on `(-3/8, 11/8)` when `p ∈ U_src`
  have hexp_props : ∀ p ∈ U_src,
      ContDiffOn ℝ (⊤ : ℕ∞) (exp_pos p) (Ioo (-3 / 8 : ℝ) (11 / 8)) ∧
      exp_pos p 0 = p.1 ∧
      exp_vel p 0 = p.2 ∧
      (∀ s ∈ Ioo (-3 / 8 : ℝ) (11 / 8),
        exp_pos p s ∈ euclidBall3 0 r_K ∧
        (∀ i : Fin 3, HasDerivAt (fun r => exp_pos p r i) (exp_vel p s i) s) ∧
        (∀ i : Fin 3, HasDerivAt (fun r => exp_vel p r i) (exp_acc p s i) s) ∧
        quadForm3 (h_L (exp_pos p s)) (exp_vel p s) = quadForm3 (h_L p.1) p.2) := by
    intro p hp
    have hp_fl := hscale_in_ball p hp
    have hcd_s : ContDiffOn ℝ (⊤ : ℕ∞) (exp_pos p) (Ioo (-3 / 8 : ℝ) (11 / 8)) := by
      have harg_cd : ContDiff ℝ (⊤ : ℕ∞)
          (fun s : ℝ => ((p.1, τ₀⁻¹ • p.2), τ₀ * s)) :=
        contDiff_const.prodMk (contDiff_const.mul contDiff_id)
      exact contDiff_fst.comp_contDiffOn
        (hψ_cd.comp harg_cd.contDiffOn fun s hs => ⟨hp_fl, hs_in_Ioo_wide s hs⟩)
    have h0_pos : exp_pos p 0 = p.1 := by
      dsimp [exp_pos]; rw [mul_zero, hψ0 _ hp_fl]
    have h0_vel : exp_vel p 0 = p.2 := by
      dsimp [exp_vel]; rw [mul_zero, hψ0 _ hp_fl, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hτ₀_pos), one_smul]
    have hode_s : ∀ s ∈ Ioo (-3 / 8 : ℝ) (11 / 8),
        exp_pos p s ∈ euclidBall3 0 r_K ∧
        (∀ i : Fin 3, HasDerivAt (fun r => exp_pos p r i) (exp_vel p s i) s) ∧
        (∀ i : Fin 3, HasDerivAt (fun r => exp_vel p r i) (exp_acc p s i) s) := by
      intro s hs
      have hψ_s := hψ_ode (p.1, τ₀⁻¹ • p.2) hp_fl (τ₀ * s) (hs_in_Ioo_wide s hs)
      have hin_K : exp_pos p s ∈ euclidBall3 0 r_K := hψ_s.1.1
      have hscale_t : HasDerivAt (fun r : ℝ => τ₀ * r) τ₀ s := by
        simpa using (hasDerivAt_id' s).const_mul τ₀
      have hcomp1 := (ContinuousLinearMap.fst ℝ Vec3 Vec3).hasFDerivAt.comp_hasDerivAt (τ₀ * s) hψ_s.2
      have hcomp2 := (ContinuousLinearMap.snd ℝ Vec3 Vec3).hasFDerivAt.comp_hasDerivAt (τ₀ * s) hψ_s.2
      refine ⟨hin_K, fun i => ?_, fun k => ?_⟩
      · have hi0 : HasDerivAt (fun t : ℝ => (ψ (p.1, τ₀⁻¹ • p.2) t).1 i)
            ((ψ (p.1, τ₀⁻¹ • p.2) (τ₀ * s)).2 i) (τ₀ * s) :=
          (coordCLM3 i).hasFDerivAt.comp_hasDerivAt (τ₀ * s) hcomp1
        have hi := hi0.comp s hscale_t
        refine hi.congr_deriv ?_
        dsimp [exp_vel]; ring
      · have hk0 : HasDerivAt (fun t : ℝ => (ψ (p.1, τ₀⁻¹ • p.2) t).2 k)
            ((F_geo (ψ (p.1, τ₀⁻¹ • p.2) (τ₀ * s))).2 k) (τ₀ * s) :=
          (coordCLM3 k).hasFDerivAt.comp_hasDerivAt (τ₀ * s) hcomp2
        have hk := (hk0.comp s hscale_t).const_mul τ₀
        refine hk.congr_deriv ?_
        dsimp [F_geo, exp_acc, exp_vel, exp_pos]
        simp only [Fin.sum_univ_three]
        ring
    have hq_const : ∀ s ∈ Ioo (-3 / 8 : ℝ) (11 / 8),
        quadForm3 (h_L (exp_pos p s)) (exp_vel p s) = quadForm3 (h_L p.1) p.2 := by
      let qf : ℝ → ℝ := fun s => quadForm3 (h_L (exp_pos p s)) (exp_vel p s)
      have hqf_hd0 : ∀ s ∈ Ioo (-3 / 8 : ℝ) (11 / 8), HasDerivAt qf 0 s := by
        intro s hs
        obtain ⟨hin_K, hpos_hd, hvel_hd⟩ := hode_s s hs
        have hxU : exp_pos p s ∈ U_x := hB_K_sub hin_K
        have hh_hd : ∀ i j : Fin 3,
            HasDerivAt (fun r => h_L (exp_pos p r) i j)
              (∑ m : Fin 3, exp_vel p s m * pderiv3 m (fun y => h_L y i j) (exp_pos p s)) s := by
          intro i j
          have hcd_ij : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => h_L y i j) (exp_pos p s) :=
            (hh_cd i j).contDiffAt (hU_x.mem_nhds hxU)
          have hdiff_ij : DifferentiableAt ℝ (fun y => h_L y i j) (exp_pos p s) :=
            (hcd_ij.of_le (by simp)).differentiableAt one_ne_zero
          have hd := hasDerivAt_comp_vec3 hdiff_ij hpos_hd
          refine hd.congr_deriv ?_
          unfold dirDeriv3; ring
        have hsum_hd :
            HasDerivAt qf
              (∑ i : Fin 3, ∑ j : Fin 3,
                ((exp_acc p s i * h_L (exp_pos p s) i j +
                  exp_vel p s i *
                    (∑ m : Fin 3, exp_vel p s m *
                      pderiv3 m (fun y => h_L y i j) (exp_pos p s))) * exp_vel p s j +
                 (exp_vel p s i * h_L (exp_pos p s) i j) * exp_acc p s j)) s := by
          unfold qf quadForm3 bilinForm3
          exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
            (((hvel_hd i).fun_mul (hh_hd i j)).fun_mul (hvel_hd j))
        refine hsum_hd.congr_deriv ?_
        simp_rw [pderiv3_metric3_eq_christoffel_sum hU_x hh_symm hh_det hxU]
        dsimp [exp_acc]
        have hsym : ∀ i j : Fin 3, h_L (exp_pos p s) i j = h_L (exp_pos p s) j i := fun i j => by
          have := congr_fun (congr_fun (hh_symm _ hxU) j) i
          simpa [Matrix.transpose_apply] using this
        simp only [Fin.sum_univ_three]
        rw [hsym 0 1, hsym 0 2, hsym 1 2]
        ring
      intro s hs
      have hu_sub : uIcc 0 s ⊆ Ioo (-3 / 8 : ℝ) (11 / 8) := by
        intro t ht
        rcases le_total 0 s with h0s | hs0
        · rw [uIcc_of_le h0s] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
        · rw [uIcc_of_ge hs0] at ht; exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩
      have hdiff0 := abs_sub_le_of_hasDerivAt_uIcc (M := 0)
        (fun t ht => hqf_hd0 t (hu_sub ht))
        (fun _ _ => by simp)
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at hdiff0
      dsimp [qf] at hdiff0
      rwa [h0_pos, h0_vel] at hdiff0
    exact ⟨hcd_s, h0_pos, h0_vel, fun s hs =>
      ⟨(hode_s s hs).1, (hode_s s hs).2.1, (hode_s s hs).2.2, hq_const s hs⟩⟩
  -- Uniform velocity cap `M_vel` on `K_cap = closedBall (0, 0) (r_src / 2) ×ˢ Icc (-1/4) (5/4)`
  let r_half : ℝ := r_src / 2
  have hr_half_pos : 0 < r_half := half_pos hr_src_pos
  let U_half : Set (Vec3 × Vec3) := ball (0, 0) r_half
  let K_cap : Set ((Vec3 × Vec3) × ℝ) :=
    closedBall ((0 : Vec3), (0 : Vec3)) r_half ×ˢ Icc (-1 / 4 : ℝ) (5 / 4)
  have hK_cap_cpt : IsCompact K_cap := isCompact_closedBall _ _ |>.prod isCompact_Icc
  have h0_Kcap : (((0 : Vec3), (0 : Vec3)), (0 : ℝ)) ∈ K_cap :=
    ⟨mem_closedBall_self hr_half_pos.le, by constructor <;> norm_num⟩
  have hvel_cont_K : ContinuousOn (fun q : (Vec3 × Vec3) × ℝ => euclidNorm3 (exp_vel q.1 q.2)) K_cap := by
    let arg_fn : (Vec3 × Vec3) × ℝ → (Vec3 × Vec3) × ℝ :=
      fun q => ((q.1.1, τ₀⁻¹ • q.1.2), τ₀ * q.2)
    have harg_cont : Continuous arg_fn := by
      dsimp [arg_fn]
      exact ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_const (y := τ₀⁻¹)).smul (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_const (y := τ₀)).mul continuous_snd)
    have hmaps : MapsTo arg_fn K_cap (ball (0, 0) r_fl ×ˢ Ioo (-ε_fl) ε_fl) := by
      intro q ⟨hq1, hq2⟩
      have hqU : q.1 ∈ U_src :=
        (closedBall_subset_ball (half_lt_self hr_src_pos)) hq1
      exact ⟨hscale_in_ball q.1 hqU,
        hs_in_Ioo_wide q.2 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩⟩
    have h1 : ContinuousOn (fun q : (Vec3 × Vec3) × ℝ => (uncurry ψ (arg_fn q)).2) K_cap :=
      continuous_snd.comp_continuousOn (hψ_cd.continuousOn.comp harg_cont.continuousOn hmaps)
    have h2 : ContinuousOn (fun q : (Vec3 × Vec3) × ℝ => exp_vel q.1 q.2) K_cap :=
      continuousOn_pi.mpr fun i => continuousOn_const.mul ((continuous_apply i).comp_continuousOn h1)
    exact continuous_euclidNorm3.comp_continuousOn h2
  obtain ⟨q_mv, _, hqmv_max⟩ := hK_cap_cpt.exists_isMaxOn ⟨_, h0_Kcap⟩ hvel_cont_K
  obtain ⟨M_vel, hM_vel_ge, hvel_cap⟩ :
      ∃ M_vel : ℝ, 1 ≤ M_vel ∧
        ∀ p ∈ U_half, ∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4), euclidNorm3 (exp_vel p s) ≤ M_vel := by
    refine ⟨euclidNorm3 (exp_vel q_mv.1 q_mv.2) + 1,
      by linarith [euclidNorm3_nonneg (exp_vel q_mv.1 q_mv.2)], fun p hp s hs => ?_⟩
    have hmem : (p, s) ∈ K_cap := ⟨ball_subset_closedBall hp, hs⟩
    have h1 : euclidNorm3 (exp_vel p s) ≤ euclidNorm3 (exp_vel q_mv.1 q_mv.2) := hqmv_max hmem
    linarith
  -- Gronwall & Taylor quadratic estimates for every `p ∈ U_half`
  obtain ⟨C_acc, hC_acc_ge, hexp_quad_est⟩ :
      ∃ C_acc : ℝ, 1 ≤ C_acc ∧
        ∀ p ∈ U_half,
          euclidNorm3 (exp_pos p 1 - (p.1 + p.2)) ≤ C_acc * euclidSqFin 3 p.2 ∧
          euclidNorm3 (exp_pos p (1 / 2) - (p.1 + (1 / 2 : ℝ) • p.2)) ≤ C_acc * euclidSqFin 3 p.2 ∧
          (∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4),
            euclidNorm3 (exp_vel p s - p.2) ≤ 2 * C_acc * euclidSqFin 3 p.2) := by
    let K_gron : ℝ := 54 * M_Γ * M_vel
    let C_acc : ℝ := 27 * M_Γ * Real.exp (2 * K_gron)
    have hC_acc_ge : 1 ≤ C_acc := by
      dsimp [C_acc]
      have : 1 ≤ Real.exp (2 * K_gron) := Real.one_le_exp (by dsimp [K_gron]; positivity)
      nlinarith [hM_Γ_pos]
    refine ⟨C_acc, hC_acc_ge, fun p hp => ?_⟩
    have hp_U : p ∈ U_src := ball_subset_ball (half_lt_self hr_src_pos).le hp
    obtain ⟨_, h0_pos, h0_vel, hode_all⟩ := hexp_props p hp_U
    have hIcc_wide : Icc (-1 / 4 : ℝ) (5 / 4) ⊆ Ioo (-3 / 8 : ℝ) (11 / 8) := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hacc_raw : ∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4), ∀ k : Fin 3,
        |exp_acc p s k| ≤ 9 * M_Γ * euclidSqFin 3 (exp_vel p s) := by
      intro s hs k
      have hin_K : exp_pos p s ∈ euclidClosedBall3 0 r_K :=
        (mem_euclidClosedBall3_iff_norm hr_K_pos.le).mpr
          ((mem_euclidBall3_iff_norm hr_K_pos).mp (hode_all s (hIcc_wide hs)).1).le
      have hv_le : ∀ i : Fin 3, |exp_vel p s i| ≤ euclidNorm3 (exp_vel p s) := fun i =>
        (norm_le_pi_norm (exp_vel p s) i).trans (norm_pi_le_euclidNorm3 _)
      dsimp [exp_acc]
      rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i : Fin 3,
          |∑ j : Fin 3, christoffel3 h_L (exp_pos p s) k i j * exp_vel p s i * exp_vel p s j| ≤
            3 * (M_Γ * euclidSqFin 3 (exp_vel p s)) := by
        intro i
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hj : ∀ j : Fin 3,
            |christoffel3 h_L (exp_pos p s) k i j * exp_vel p s i * exp_vel p s j| ≤
              M_Γ * euclidSqFin 3 (exp_vel p s) := by
          intro j
          rw [abs_mul, abs_mul, mul_assoc]
          have hprod : |exp_vel p s i| * |exp_vel p s j| ≤ euclidSqFin 3 (exp_vel p s) := by
            rw [← sq_euclidNorm3', sq]
            exact mul_le_mul (hv_le i) (hv_le j) (abs_nonneg _) (euclidNorm3_nonneg _)
          exact mul_le_mul (hΓ_bdd _ hin_K k i j) hprod (by positivity) (by positivity)
        simpa [Fin.sum_univ_three] using Finset.sum_le_sum (s := univ) fun j _ => hj j
      have hsum3 := Finset.sum_le_sum (s := univ) fun i _ => hterm i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum3
      linarith
    have hsq_gron : ∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4),
        euclidSqFin 3 (exp_vel p s) ≤ Real.exp (2 * K_gron) * euclidSqFin 3 p.2 := by
      intro s hs
      let f : ℝ → ℝ := fun t => euclidSqFin 3 (exp_vel p t)
      let f' : ℝ → ℝ := fun t => ∑ k : Fin 3, 2 * exp_vel p t k * exp_acc p t k
      have hu_sub : uIcc 0 s ⊆ Icc (-1 / 4 : ℝ) (5 / 4) := by
        intro t ht
        rcases le_total 0 s with h0s | hs0
        · rw [uIcc_of_le h0s] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
        · rw [uIcc_of_ge hs0] at ht; exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩
      have hf_nn : ∀ t ∈ uIcc 0 s, 0 ≤ f t := fun t _ => euclidSqFin_nonneg 3 _
      have hf_hd : ∀ t ∈ uIcc 0 s, HasDerivAt f (f' t) t := by
        intro t ht
        have hvel_hd := (hode_all t (hIcc_wide (hu_sub ht))).2.2.1
        dsimp [f, f']; unfold euclidSqFin
        refine HasDerivAt.fun_sum fun k _ => ?_
        simpa only [← sq] using ((hvel_hd k).fun_mul (hvel_hd k)).congr_deriv (by ring)
      have hf_bd : ∀ t ∈ uIcc 0 s, |f' t| ≤ K_gron * f t := by
        intro t ht
        have ht_Icc := hu_sub ht
        dsimp [f', f]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hk : ∀ k : Fin 3,
            |2 * exp_vel p t k * exp_acc p t k| ≤
              (18 * M_Γ * M_vel) * euclidSqFin 3 (exp_vel p t) := by
          intro k
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hvk : |exp_vel p t k| ≤ M_vel :=
            ((norm_le_pi_norm (exp_vel p t) k).trans (norm_pi_le_euclidNorm3 _)).trans
              (hvel_cap p hp t ht_Icc)
          have hak := hacc_raw t ht_Icc k
          calc 2 * |exp_vel p t k| * |exp_acc p t k|
              ≤ 2 * M_vel * (9 * M_Γ * euclidSqFin 3 (exp_vel p t)) := by
                have := mul_le_mul hvk hak (abs_nonneg _) (by positivity)
                linarith
            _ = (18 * M_Γ * M_vel) * euclidSqFin 3 (exp_vel p t) := by ring
        have hsum := Finset.sum_le_sum (s := univ) fun k _ => hk k
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hsum
        dsimp [K_gron]; linarith
      have hgr := gronwall_le_exp_of_hasDerivAt_uIcc hf_nn hf_hd hf_bd
      dsimp [f] at hgr
      rw [h0_vel, sub_zero] at hgr
      have hs_abs : |s| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hK_nn : 0 ≤ K_gron := by dsimp [K_gron]; positivity
      have hexp_le : Real.exp (K_gron * |s|) ≤ Real.exp (2 * K_gron) :=
        Real.exp_le_exp.mpr (by
          calc K_gron * |s| ≤ K_gron * 2 := mul_le_mul_of_nonneg_left hs_abs hK_nn
            _ = 2 * K_gron := mul_comm _ _)
      exact hgr.trans (mul_le_mul_of_nonneg_right hexp_le (euclidSqFin_nonneg 3 _))
    have hacc_est : ∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4), ∀ k : Fin 3,
        |exp_acc p s k| ≤ (9 * M_Γ * Real.exp (2 * K_gron)) * euclidSqFin 3 p.2 := by
      intro s hs k
      calc |exp_acc p s k|
          ≤ 9 * M_Γ * euclidSqFin 3 (exp_vel p s) := hacc_raw s hs k
        _ ≤ 9 * M_Γ * (Real.exp (2 * K_gron) * euclidSqFin 3 p.2) :=
            mul_le_mul_of_nonneg_left (hsq_gron s hs) (by positivity)
        _ = (9 * M_Γ * Real.exp (2 * K_gron)) * euclidSqFin 3 p.2 := by ring
    let B_acc : ℝ := (9 * M_Γ * Real.exp (2 * K_gron)) * euclidSqFin 3 p.2
    have hB_acc_nn : 0 ≤ B_acc :=
      mul_nonneg (by positivity) (euclidSqFin_nonneg 3 p.2)
    have htaylor_b : ∀ b ∈ Icc (0 : ℝ) 1,
        euclidNorm3 (exp_pos p b - (p.1 + b • p.2)) ≤ C_acc * euclidSqFin 3 p.2 := by
      intro b hb
      have hu_b : uIcc 0 b ⊆ Icc (-1 / 4 : ℝ) (5 / 4) := fun t ht => by
        rw [uIcc_of_le hb.1] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩
      have hcoord : ∀ k : Fin 3, |(exp_pos p b - (p.1 + b • p.2)) k| ≤ B_acc := by
        intro k
        have htay := taylor2_rem_le_of_hasDerivAt_uIcc (M := B_acc) hB_acc_nn
          (fun t ht => (hode_all t (hIcc_wide (hu_b ht))).2.1 k)
          (fun t ht => (hode_all t (hIcc_wide (hu_b ht))).2.2.1 k)
          (fun t ht => hacc_est t (hu_b ht) k)
        rw [h0_pos, h0_vel, sub_zero] at htay
        have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
        have hrew : (exp_pos p b - (p.1 + b • p.2)) k = exp_pos p b k - (p.1 k + b * p.2 k) := by
          simp
        rw [hrew]
        exact htay.trans (mul_le_of_le_one_right hB_acc_nn hb2)
      refine (euclidNorm3_le_two_mul_norm_pi _).trans ?_
      have hpi : ‖exp_pos p b - (p.1 + b • p.2)‖ ≤ B_acc :=
        (pi_norm_le_iff_of_nonneg hB_acc_nn).mpr fun k => by
          simpa [Real.norm_eq_abs] using hcoord k
      dsimp [C_acc, B_acc] at hpi ⊢
      linarith [hB_acc_nn]
    have hvel_diff : ∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4),
        euclidNorm3 (exp_vel p s - p.2) ≤ 2 * C_acc * euclidSqFin 3 p.2 := by
      intro s hs
      have hu_s : uIcc 0 s ⊆ Icc (-1 / 4 : ℝ) (5 / 4) := by
        intro t ht
        rcases le_total 0 s with h0s | hs0
        · rw [uIcc_of_le h0s] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
        · rw [uIcc_of_ge hs0] at ht; exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩
      have hcoord : ∀ k : Fin 3, |(exp_vel p s - p.2) k| ≤ (5 / 4 : ℝ) * B_acc := by
        intro k
        have hmvt := abs_sub_le_of_hasDerivAt_uIcc (M := B_acc)
          (fun t ht => (hode_all t (hIcc_wide (hu_s ht))).2.2.1 k)
          (fun t ht => hacc_est t (hu_s ht) k)
        rw [h0_vel, sub_zero] at hmvt
        have hs_abs : |s| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        calc |exp_vel p s k - p.2 k|
            ≤ B_acc * (5 / 4) := hmvt.trans (mul_le_mul_of_nonneg_left hs_abs hB_acc_nn)
          _ = (5 / 4 : ℝ) * B_acc := by ring
      refine (euclidNorm3_le_two_mul_norm_pi _).trans ?_
      have hpi : ‖exp_vel p s - p.2‖ ≤ (5 / 4 : ℝ) * B_acc :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => by
          simpa [Real.norm_eq_abs] using hcoord k
      dsimp [C_acc, B_acc] at hpi ⊢
      linarith [hB_acc_nn]
    refine ⟨?_, htaylor_b (1 / 2) (by constructor <;> norm_num), hvel_diff⟩
    simpa using htaylor_b 1 (by constructor <;> norm_num)
  -- Endpoint map `E(x, v) = (x, exp_pos (x, v) 1)` and inverse function theorem at `(0, 0)`
  let E_map : Vec3 × Vec3 → Vec3 × Vec3 := fun p => (p.1, exp_pos p 1)
  have hE_cd : ContDiffOn ℝ (⊤ : ℕ∞) E_map U_half := by
    have harg_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec3 => ((p.1, τ₀⁻¹ • p.2), τ₀ * (1 : ℝ))) :=
      (contDiff_fst.prodMk ((contDiff_const (c := τ₀⁻¹)).smul contDiff_snd)).prodMk
        contDiff_const
    have hmaps : MapsTo (fun p : Vec3 × Vec3 => ((p.1, τ₀⁻¹ • p.2), τ₀ * (1 : ℝ)))
        U_half (ball (0, 0) r_fl ×ˢ Ioo (-ε_fl) ε_fl) := by
      intro p hp
      have hpU : p ∈ U_src := ball_subset_ball (half_lt_self hr_src_pos).le hp
      exact ⟨hscale_in_ball p hpU, hs_in_Ioo 1 (by constructor <;> norm_num)⟩
    exact contDiff_fst.contDiffOn.prodMk
      (contDiff_fst.comp_contDiffOn (hψ_cd.comp harg_cd.contDiffOn hmaps))
  have h0_Uhalf : ((0 : Vec3), (0 : Vec3)) ∈ U_half := mem_ball_self hr_half_pos
  have hE0 : E_map (0, 0) = (0, 0) := by
    have h1 := (hexp_quad_est (0, 0) h0_Uhalf).1
    have hsq0 : euclidSqFin 3 (0 : Vec3) = 0 := by unfold euclidSqFin; simp
    rw [hsq0, mul_zero, add_zero] at h1
    have heq0 : exp_pos (0, 0) 1 = 0 := by
      have := (euclidNorm3_eq_zero_iff _).mp (le_antisymm h1 (euclidNorm3_nonneg _))
      simpa using this
    dsimp [E_map]; rw [heq0]
  let L₀_clm : Vec3 × Vec3 →L[ℝ] Vec3 × Vec3 :=
    (ContinuousLinearMap.fst ℝ Vec3 Vec3).prod
      (ContinuousLinearMap.fst ℝ Vec3 Vec3 + ContinuousLinearMap.snd ℝ Vec3 Vec3)
  let L₀_inv : Vec3 × Vec3 →L[ℝ] Vec3 × Vec3 :=
    (ContinuousLinearMap.fst ℝ Vec3 Vec3).prod
      (ContinuousLinearMap.snd ℝ Vec3 Vec3 - ContinuousLinearMap.fst ℝ Vec3 Vec3)
  let L₀ : (Vec3 × Vec3) ≃L[ℝ] (Vec3 × Vec3) :=
    ContinuousLinearEquiv.equivOfInverse L₀_clm L₀_inv
      (fun p => by ext <;> simp [L₀_clm, L₀_inv])
      (fun p => by ext <;> simp [L₀_clm, L₀_inv])
  have hE_fderiv0 : HasFDerivAt E_map (L₀ : Vec3 × Vec3 →L[ℝ] Vec3 × Vec3) (0, 0) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hC_acc_pos : 0 < C_acc := by linarith [hC_acc_ge]
    let δ₀ : ℝ := min r_half (ε / (4 * C_acc))
    have hδ₀_pos : 0 < δ₀ := lt_min hr_half_pos (by positivity)
    filter_upwards [ball_mem_nhds (0 : Vec3 × Vec3) hδ₀_pos] with p hp
    have hp_half : p ∈ U_half :=
      ball_subset_ball (min_le_left _ _) hp
    rw [mem_ball, dist_zero_right] at hp
    have hp_le : ‖p‖ ≤ ε / (4 * C_acc) := le_of_lt (hp.trans_le (min_le_right _ _))
    have h0p : ((0 : Vec3), (0 : Vec3)) + p = p := by ext <;> simp
    have hsub0 : E_map p - ((0 : Vec3), (0 : Vec3)) = E_map p := by ext <;> simp
    rw [h0p, hE0, hsub0]
    have hdiff_E : E_map p - (L₀ : Vec3 × Vec3 →L[ℝ] Vec3 × Vec3) p =
        (0, exp_pos p 1 - (p.1 + p.2)) := by
      ext <;> simp [E_map, L₀, L₀_clm]
    rw [hdiff_E, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    have h1 := (norm_pi_le_euclidNorm3 _).trans (hexp_quad_est p hp_half).1
    have h2 : euclidSqFin 3 p.2 ≤ 4 * ‖p‖ ^ 2 := by
      rw [← sq_euclidNorm3']
      have hv : euclidNorm3 p.2 ≤ 2 * ‖p‖ :=
        (euclidNorm3_le_two_mul_norm_pi p.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le p) (by norm_num))
      have := mul_self_le_mul_self (euclidNorm3_nonneg p.2) hv
      nlinarith
    calc ‖exp_pos p 1 - (p.1 + p.2)‖
        ≤ C_acc * (4 * ‖p‖ ^ 2) := h1.trans (mul_le_mul_of_nonneg_left h2 hC_acc_pos.le)
      _ = (4 * C_acc * ‖p‖) * ‖p‖ := by ring
      _ ≤ ε * ‖p‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg p)
          have h4pos : 0 < 4 * C_acc := by positivity
          have := (le_div_iff₀ h4pos).mp hp_le
          linarith
  have hE_at : ContDiffAt ℝ (⊤ : ℕ∞) E_map (0, 0) :=
    hE_cd.contDiffAt (isOpen_ball.mem_nhds h0_Uhalf)
  let e := hE_at.toOpenPartialHomeomorph E_map hE_fderiv0 (by simp)
  have he_coe : (e : Vec3 × Vec3 → Vec3 × Vec3) = E_map :=
    hE_at.toOpenPartialHomeomorph_coe hE_fderiv0 (by simp)
  have h0_src : ((0 : Vec3), (0 : Vec3)) ∈ e.source :=
    hE_at.mem_toOpenPartialHomeomorph_source hE_fderiv0 (by simp)
  have h0_tgt : ((0 : Vec3), (0 : Vec3)) ∈ e.target := by
    rw [← hE0]; exact hE_at.image_mem_toOpenPartialHomeomorph_target hE_fderiv0 (by simp)
  have hsymm0 : e.symm (0, 0) = (0, 0) := by
    have h1 := e.left_inv h0_src
    rwa [he_coe, hE0] at h1
  -- Pick `r_bvp > 0` so `euclidBall3 0 r_bvp ×ˢ euclidBall3 0 r_bvp ⊆ e.target`,
  -- `e.symm` maps it into `U_half` with `euclidNorm3 ((e.symm q).2) ≤ 1 / (4 * C_acc)`,
  -- and `8 * r_bvp ≤ r_K`.
  have hC_acc_pos : 0 < C_acc := by linarith [hC_acc_ge]
  let r_small_src : ℝ := min r_half (1 / (16 * C_acc))
  have hr_small_pos : 0 < r_small_src := lt_min hr_half_pos (by positivity)
  have hsymm_ca : ContinuousAt e.symm (0, 0) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h0_tgt)
  have hev_tgt : ∀ᶠ q in 𝓝 ((0 : Vec3), (0 : Vec3)),
      q ∈ e.target ∧ e.symm q ∈ ball (0 : Vec3 × Vec3) r_small_src := by
    refine Filter.inter_mem (e.open_target.mem_nhds h0_tgt) ?_
    have hmem : ball (0 : Vec3 × Vec3) r_small_src ∈ 𝓝 (e.symm (0, 0)) := by
      rw [hsymm0]; exact ball_mem_nhds _ hr_small_pos
    exact hsymm_ca hmem
  obtain ⟨δ_tgt, hδ_tgt, hball_tgt⟩ := Metric.eventually_nhds_iff_ball.mp hev_tgt
  let r_bvp : ℝ := min (δ_tgt / 2) (r_K / 9)
  have hr_bvp_pos : 0 < r_bvp := lt_min (half_pos hδ_tgt) (by positivity)
  have h8r_sub : euclidClosedBall3 0 (9 * r_bvp) ⊆ U_x := by
    intro x hx
    apply hK_x_sub
    rw [mem_euclidClosedBall3_iff_norm hr_K_pos.le]
    have h1 := (mem_euclidClosedBall3_iff_norm (by positivity)).mp hx
    have h2 : 9 * r_bvp ≤ r_K := by
      have : r_bvp ≤ r_K / 9 := min_le_right _ _; linarith
    linarith
  have hprod_in_ball : ∀ x₀ ∈ euclidBall3 0 r_bvp, ∀ x₁ ∈ euclidBall3 0 r_bvp,
      (x₀, x₁) ∈ ball ((0 : Vec3), (0 : Vec3)) δ_tgt := by
    intro x₀ hx₀ x₁ hx₁
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    have h0 : ‖x₀‖ < δ_tgt := by
      have h1 := norm_pi_le_euclidNorm3 (x₀ - 0)
      have h2 := (mem_euclidBall3_iff_norm hr_bvp_pos).mp hx₀
      have h3 : r_bvp ≤ δ_tgt / 2 := min_le_left _ _
      rw [sub_zero] at h1 h2; linarith
    have h1' : ‖x₁‖ < δ_tgt := by
      have h1 := norm_pi_le_euclidNorm3 (x₁ - 0)
      have h2 := (mem_euclidBall3_iff_norm hr_bvp_pos).mp hx₁
      have h3 : r_bvp ≤ δ_tgt / 2 := min_le_left _ _
      rw [sub_zero] at h1 h2; linarith
    exact max_lt h0 h1'
  let γ : Vec3 → Vec3 → ℝ → Vec3 := fun x₀ x₁ s => exp_pos (e.symm (x₀, x₁)) s
  let V : Vec3 → Vec3 → ℝ → Vec3 := fun x₀ x₁ s => exp_vel (e.symm (x₀, x₁)) s
  let A_raw : Vec3 → Vec3 → ℝ → Vec3 := fun x₀ x₁ s => exp_acc (e.symm (x₀, x₁)) s
  let C_bvp : ℝ := 16 * C_acc
  have hC_bvp_ge : 1 ≤ C_bvp := by dsimp [C_bvp]; linarith [hC_acc_ge]
  refine ⟨r_bvp, C_bvp, γ, V, A_raw, hr_bvp_pos, hC_bvp_ge, h8r_sub, ?_, ?_⟩
  · -- Continuity of `(x₀, x₁) ↦ V x₀ x₁ 0 = (e.symm (x₀, x₁)).2`
    intro q ⟨hq0, hq1⟩
    have hbt := hball_tgt q (hprod_in_ball q.1 hq0 q.2 hq1)
    have hp_U : e.symm q ∈ U_src :=
      ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr_src_pos).le) hbt.2
    have hev_eq : (fun z : Vec3 × Vec3 => V z.1 z.2 0) =ᶠ[𝓝 q]
        fun z => (e.symm z).2 := by
      have hopen_prod : IsOpen (euclidBall3 0 r_bvp ×ˢ euclidBall3 0 r_bvp) :=
        (isOpen_euclidBall3 0 r_bvp).prod (isOpen_euclidBall3 0 r_bvp)
      filter_upwards [hopen_prod.mem_nhds ⟨hq0, hq1⟩] with z ⟨hz0, hz1⟩
      have hbz := hball_tgt z (hprod_in_ball z.1 hz0 z.2 hz1)
      have hzU : e.symm z ∈ U_src :=
        ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr_src_pos).le) hbz.2
      exact (hexp_props (e.symm z) hzU).2.2.1
    have hca_symm : ContinuousAt (fun z => (e.symm z).2) q :=
      continuousAt_snd.comp (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hbt.1))
    exact (hca_symm.congr hev_eq.symm).continuousWithinAt
  · intro x₀ hx₀ x₁ hx₁
    have hbt := hball_tgt (x₀, x₁) (hprod_in_ball x₀ hx₀ x₁ hx₁)
    let p := e.symm (x₀, x₁)
    have hp_half : p ∈ U_half := ball_subset_ball (min_le_left _ _) hbt.2
    have hp_U : p ∈ U_src := ball_subset_ball (half_lt_self hr_src_pos).le hp_half
    have hEp : E_map p = (x₀, x₁) := by
      rw [← he_coe]; exact e.right_inv hbt.1
    have hp1_eq : p.1 = x₀ := congr_arg Prod.fst hEp
    have hexp1_eq : exp_pos p 1 = x₁ := congr_arg Prod.snd hEp
    obtain ⟨hcd_wide, h0_pos, h0_vel, hode_wide⟩ := hexp_props p hp_U
    obtain ⟨hend1, hend_half, hvel_diff⟩ := hexp_quad_est p hp_half
    have hIoo_sub : Ioo (-1 / 4 : ℝ) (5 / 4) ⊆ Ioo (-3 / 8 : ℝ) (11 / 8) := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    -- Smallness of `p.2` (`euclidNorm3 p.2 ≤ 1 / (4 * C_acc)`) gives `euclidNorm3 p.2 ≤ 2 * euclidNorm3 (x₁ - x₀)`
    have hp2_small : euclidNorm3 p.2 ≤ 1 / (4 * C_acc) := by
      have h1 : ‖p‖ < 1 / (16 * C_acc) := by
        have hm : p ∈ ball (0 : Vec3 × Vec3) r_small_src := hbt.2
        rw [mem_ball, dist_zero_right] at hm
        exact hm.trans_le (min_le_right _ _)
      have h2 : euclidNorm3 p.2 ≤ 2 * ‖p‖ :=
        (euclidNorm3_le_two_mul_norm_pi p.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le p) (by norm_num))
      have : 2 * (1 / (16 * C_acc)) ≤ 1 / (4 * C_acc) := by
        field_simp [ne_of_gt hC_acc_pos]; norm_num
      linarith
    have hp2_le_dx : euclidNorm3 p.2 ≤ 2 * euclidNorm3 (x₁ - x₀) := by
      rw [hp1_eq, hexp1_eq] at hend1
      have htri : euclidNorm3 p.2 ≤
          euclidNorm3 (x₁ - x₀) + euclidNorm3 (x₁ - (x₀ + p.2)) := by
        have ht := euclidNorm3_triangle (x₀ + p.2) x₁ x₀
        rw [add_sub_cancel_left, euclidNorm3_sub_comm (x₀ + p.2) x₁] at ht
        linarith
      have hrem_half : C_acc * euclidSqFin 3 p.2 ≤ (1 / 4 : ℝ) * euclidNorm3 p.2 := by
        rw [← sq_euclidNorm3', sq, ← mul_assoc]
        have h1 : C_acc * euclidNorm3 p.2 ≤ 1 / 4 := by
          have hpos : 0 < 4 * C_acc := by positivity
          have := (le_div_iff₀ hpos).mp hp2_small
          linarith
        exact mul_le_mul_of_nonneg_right h1 (euclidNorm3_nonneg _)
      linarith [euclidNorm3_nonneg (x₁ - x₀)]
    have hp2_sq_le : euclidSqFin 3 p.2 ≤ 4 * euclidSqFin 3 (x₁ - x₀) := by
      rw [← sq_euclidNorm3', ← sq_euclidNorm3']
      have := mul_self_le_mul_self (euclidNorm3_nonneg p.2) hp2_le_dx
      nlinarith
    -- Velocity bound on `(-1/4, 5/4)` keeps `γ x₀ x₁ s ∈ euclidBall3 0 (8 * r_bvp)`
    have hV_le_dx : ∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4),
        euclidNorm3 (V x₀ x₁ s) ≤ 3 * euclidNorm3 (x₁ - x₀) := by
      intro s hs
      have hvd := hvel_diff s hs
      have htri : euclidNorm3 (exp_vel p s) ≤
          euclidNorm3 p.2 + euclidNorm3 (exp_vel p s - p.2) := by
        have ht := euclidNorm3_triangle (exp_vel p s) p.2 0
        simp only [sub_zero] at ht
        linarith
      have hrem : 2 * C_acc * euclidSqFin 3 p.2 ≤ (1 / 2 : ℝ) * euclidNorm3 p.2 := by
        rw [← sq_euclidNorm3', sq]
        have h1 : 2 * C_acc * euclidNorm3 p.2 ≤ 1 / 2 := by
          have hpos : 0 < 4 * C_acc := by positivity
          have := (le_div_iff₀ hpos).mp hp2_small
          linarith
        calc 2 * C_acc * (euclidNorm3 p.2 * euclidNorm3 p.2)
            = (2 * C_acc * euclidNorm3 p.2) * euclidNorm3 p.2 := by ring
          _ ≤ (1 / 2) * euclidNorm3 p.2 :=
              mul_le_mul_of_nonneg_right h1 (euclidNorm3_nonneg _)
      change euclidNorm3 (exp_vel p s) ≤ _
      linarith
    have hγ_in_8r : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), γ x₀ x₁ s ∈ euclidBall3 0 (9 * r_bvp) := by
      intro s hs
      rw [mem_euclidBall3_iff_norm (by positivity), sub_zero]
      have hs_Icc : s ∈ Icc (-1 / 4 : ℝ) (5 / 4) := ⟨hs.1.le, hs.2.le⟩
      have hu_s : uIcc 0 s ⊆ Icc (-1 / 4 : ℝ) (5 / 4) := by
        intro t ht
        rcases le_total 0 s with h0s | hs0
        · rw [uIcc_of_le h0s] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2, hs_Icc.2]⟩
        · rw [uIcc_of_ge hs0] at ht; exact ⟨by linarith [ht.1, hs_Icc.1], by linarith [ht.2]⟩
      have hdx_lt : euclidNorm3 (x₁ - x₀) < 2 * r_bvp := by
        have h0' := (mem_euclidBall3_iff_norm hr_bvp_pos).mp hx₀
        have h1' := (mem_euclidBall3_iff_norm hr_bvp_pos).mp hx₁
        have ht := euclidNorm3_triangle x₁ 0 x₀
        rw [euclidNorm3_sub_comm 0 x₀] at ht
        linarith
      have h3dx_nn : 0 ≤ 3 * euclidNorm3 (x₁ - x₀) :=
        mul_nonneg (by norm_num) (euclidNorm3_nonneg (x₁ - x₀))
      have hdiff_eucl : euclidNorm3 (exp_pos p s - x₀) ≤ (15 / 4 : ℝ) * euclidNorm3 (x₁ - x₀) := by
        by_cases hzero : exp_pos p s - x₀ = 0
        · rw [hzero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; linarith
        · have hn_pos : 0 < euclidNorm3 (exp_pos p s - x₀) :=
            lt_of_le_of_ne (euclidNorm3_nonneg _) fun h =>
              hzero ((euclidNorm3_eq_zero_iff _).mp h.symm)
          let u : Vec3 := (euclidNorm3 (exp_pos p s - x₀))⁻¹ • (exp_pos p s - x₀)
          have hu_sq : euclidSqFin 3 u = 1 := by
            dsimp [u]; rw [euclidSq3_smul, ← sq_euclidNorm3']; field_simp [ne_of_gt hn_pos]
          let g_u : ℝ → ℝ := fun t => euclidDot3 u (exp_pos p t - x₀)
          have hIcc_to_wide : Icc (-1 / 4 : ℝ) (5 / 4) ⊆ Ioo (-3 / 8 : ℝ) (11 / 8) := fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hgu_hd : ∀ t ∈ uIcc 0 s, HasDerivAt g_u (euclidDot3 u (exp_vel p t)) t := by
            intro t ht
            unfold g_u euclidDot3
            exact HasDerivAt.fun_sum fun i _ =>
              (((hode_wide t (hIcc_to_wide (hu_s ht))).2.1 i).sub_const (x₀ i)).const_mul (u i)
          have hgu_bd : ∀ t ∈ uIcc 0 s, |euclidDot3 u (exp_vel p t)| ≤ 3 * euclidNorm3 (x₁ - x₀) := by
            intro t ht
            have hcs := abs_euclidDot3_le u (exp_vel p t)
            rw [hu_sq, Real.sqrt_one, one_mul, ← euclidNorm3_eq_sqrt] at hcs
            exact hcs.trans (hV_le_dx t (hu_s ht))
          have hmvt := abs_sub_le_of_hasDerivAt_uIcc hgu_hd hgu_bd
          have hg0 : g_u 0 = 0 := by
            dsimp [g_u]; rw [h0_pos, hp1_eq, sub_self]; unfold euclidDot3; simp
          have hgs : g_u s = euclidNorm3 (exp_pos p s - x₀) := by
            dsimp [g_u, u]; unfold euclidDot3
            have : (∑ i : Fin 3, ((euclidNorm3 (exp_pos p s - x₀))⁻¹ * (exp_pos p s - x₀) i) *
                (exp_pos p s - x₀) i) =
                (euclidNorm3 (exp_pos p s - x₀))⁻¹ * euclidSqFin 3 (exp_pos p s - x₀) := by
              unfold euclidSqFin; simp only [Fin.sum_univ_three]; ring
            change (∑ i : Fin 3, ((euclidNorm3 (exp_pos p s - x₀))⁻¹ * (exp_pos p s - x₀) i) *
                (exp_pos p s - x₀) i) = _
            rw [this, ← sq_euclidNorm3']; field_simp [ne_of_gt hn_pos]
          rw [hg0, hgs, sub_zero, sub_zero, abs_of_pos hn_pos] at hmvt
          have hs_abs : |s| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
          calc euclidNorm3 (exp_pos p s - x₀)
              ≤ (3 * euclidNorm3 (x₁ - x₀)) * (5 / 4) :=
                hmvt.trans (mul_le_mul_of_nonneg_left hs_abs h3dx_nn)
            _ = (15 / 4 : ℝ) * euclidNorm3 (x₁ - x₀) := by ring
      have hx₀_lt : euclidNorm3 x₀ < r_bvp := by
        simpa using (mem_euclidBall3_iff_norm hr_bvp_pos).mp hx₀
      have htri := euclidNorm3_triangle (exp_pos p s) x₀ 0
      simp only [sub_zero] at htri
      change euclidNorm3 (exp_pos p s) < 9 * r_bvp
      linarith
    refine ⟨hcd_wide.mono hIoo_sub, hγ_in_8r, ?_, hexp1_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [γ]; rw [h0_pos, hp1_eq]
    · intro s hs i; exact (hode_wide s (hIoo_sub hs)).2.1 i
    · intro s hs i; exact (hode_wide s (hIoo_sub hs)).2.2.1 i
    · intro s hs k
      dsimp [A_raw, γ, V, exp_acc]; ring
    · intro s hs
      dsimp [γ, V]
      rw [(hode_wide s (hIoo_sub hs)).2.2.2, h0_vel, hp1_eq]
    · -- `euclidNorm3 (V x₀ x₁ s - (x₁ - x₀)) ≤ C_bvp * euclidSqFin 3 (x₁ - x₀)` on `[-1/4, 5/4]`
      intro s hs
      have h1 := hvel_diff s hs
      have h2 : euclidNorm3 (p.2 - (x₁ - x₀)) ≤ C_acc * euclidSqFin 3 p.2 := by
        rw [hp1_eq, hexp1_eq] at hend1
        have : p.2 - (x₁ - x₀) = -(x₁ - (x₀ + p.2)) := by abel
        rw [this, euclidNorm3_neg]; exact hend1
      have htri := euclidNorm3_triangle (exp_vel p s) p.2 (x₁ - x₀)
      have hmul_sq : C_acc * euclidSqFin 3 p.2 ≤ 4 * (C_acc * euclidSqFin 3 (x₁ - x₀)) := by
        have := mul_le_mul_of_nonneg_left hp2_sq_le hC_acc_pos.le
        linarith
      have hnn_sq : 0 ≤ C_acc * euclidSqFin 3 (x₁ - x₀) :=
        mul_nonneg hC_acc_pos.le (euclidSqFin_nonneg 3 (x₁ - x₀))
      change euclidNorm3 (exp_vel p s - (x₁ - x₀)) ≤ (16 * C_acc) * euclidSqFin 3 (x₁ - x₀)
      linarith
    · -- Midpoint estimate `|γ(1/2) - (x₀ + x₁)/2| ≤ C_bvp * |x₁ - x₀|²`
      rw [hp1_eq] at hend_half
      rw [hp1_eq, hexp1_eq] at hend1
      have hrew : exp_pos p (1 / 2) - (1 / 2 : ℝ) • (x₀ + x₁) =
          (exp_pos p (1 / 2) - (x₀ + (1 / 2 : ℝ) • p.2)) +
          -((1 / 2 : ℝ) • (x₁ - (x₀ + p.2))) := by
        ext i; simp; ring
      have htri := euclidNorm3_add_le
        (exp_pos p (1 / 2) - (x₀ + (1 / 2 : ℝ) • p.2))
        (-((1 / 2 : ℝ) • (x₁ - (x₀ + p.2))))
      rw [euclidNorm3_neg, euclidNorm3_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      have hmul_sq : C_acc * euclidSqFin 3 p.2 ≤ 4 * (C_acc * euclidSqFin 3 (x₁ - x₀)) := by
        have := mul_le_mul_of_nonneg_left hp2_sq_le hC_acc_pos.le
        linarith
      have hnn_sq : 0 ≤ C_acc * euclidSqFin 3 (x₁ - x₀) :=
        mul_nonneg hC_acc_pos.le (euclidSqFin_nonneg 3 (x₁ - x₀))
      change euclidNorm3 (exp_pos p (1 / 2) - (1 / 2 : ℝ) • (x₀ + x₁)) ≤
        (16 * C_acc) * euclidSqFin 3 (x₁ - x₀)
      rw [hrew]
      linarith
    · -- Euclidean length bound `∫_0^1 |V(s)| ds ≤ C_bvp * |x₁ - x₀|`
      have hV_cont : ContinuousOn (fun s : ℝ => Real.sqrt (euclidSqFin 3 (V x₀ x₁ s)))
          (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        have hV_pi : ContinuousOn (V x₀ x₁) (Icc 0 1) :=
          continuousOn_pi.mpr fun i s hs =>
            ((hode_wide s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.1 i).continuousAt.continuousWithinAt
        exact continuous_euclidNorm3.comp_continuousOn hV_pi
      have hint_le :
          (∫ s in (0 : ℝ)..1, Real.sqrt (euclidSqFin 3 (V x₀ x₁ s))) ≤
            ∫ _ in (0 : ℝ)..1, (3 * euclidNorm3 (x₁ - x₀)) := by
        refine intervalIntegral.integral_mono_on zero_le_one hV_cont.intervalIntegrable
          intervalIntegrable_const fun s hs => ?_
        exact hV_le_dx s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint_le
      dsimp [C_bvp]
      nlinarith [hC_acc_ge, euclidNorm3_nonneg (x₁ - x₀)]

/-- Affine-linear pushforward of `3D` Christoffel contractions: if `h_L x = Lᵀ * h(q₀ + L *ᵥ x) * L`
for an invertible `3 × 3` matrix `L`, then pushing any `h_L`-geodesic forward by `x ↦ q₀ + L *ᵥ x`
produces an `h`-geodesic. -/
lemma christoffel3_linearChart_pushforward
    {U_q : Set Vec3} (hU_q : IsOpen U_q) {h : Sym2Field3}
    (hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) U_q)
    (hh_det : ∀ q ∈ U_q, IsUnit (h q).det)
    {q₀ : Vec3} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det)
    {x : Vec3} (hx : q₀ + L.mulVec x ∈ U_q) (v : Vec3) (u : Fin 3) :
    let h_L : Sym2Field3 := fun y => L.transpose * h (q₀ + L.mulVec y) * L
    L.mulVec (fun k => ∑ a : Fin 3, ∑ b : Fin 3, christoffel3 h_L x k a b * v a * v b) u =
      ∑ r : Fin 3, ∑ t : Fin 3,
        christoffel3 h (q₀ + L.mulVec x) u r t * (L.mulVec v r) * (L.mulVec v t) := by
  intro h_L
  let q : Vec3 := q₀ + L.mulVec x
  have hq : q ∈ U_q := hx
  let U_x : Set Vec3 := {y : Vec3 | q₀ + L.mulVec y ∈ U_q}
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 => q₀ + L.mulVec y) := by
    refine contDiff_const.add (contDiff_pi.mpr fun p => ?_)
    have hfn : (fun y : Vec3 => (L.mulVec y) p) =
        fun y : Vec3 => ∑ c : Fin 3, L p c * coordCLM3 c y := by
      ext y; simp [Matrix.mulVec, dotProduct, coordCLM3]
    rw [hfn]
    exact ContDiff.sum fun c _ => contDiff_const.mul (coordCLM3 c).contDiff
  have hU_x : IsOpen U_x := hU_q.preimage hφ_cd.continuous
  have hx_Ux : x ∈ U_x := hq
  have hhL_det_x : IsUnit (h_L x).det := by
    dsimp [h_L]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hL.mul (hh_det q hq)).mul hL
  have hpderiv_hL : ∀ c a b : Fin 3,
      pderiv3 c (fun y => h_L y a b) x =
        ∑ p : Fin 3, ∑ r : Fin 3, ∑ t : Fin 3,
          L p a * L r b * L t c * pderiv3 t (fun z => h z p r) q := by
    intro c a b
    have hcomp_diff : ∀ p r : Fin 3,
        HasDerivAt (fun s : ℝ => h (q₀ + L.mulVec (x + s • basisVec3 c)) p r)
          (∑ t : Fin 3, L t c * pderiv3 t (fun z => h z p r) q) 0 := by
      intro p r
      have hcd_pr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => h z p r) q :=
        (hh_cd p r).contDiffAt (hU_q.mem_nhds hq)
      have hdiff_pr : DifferentiableAt ℝ (fun z => h z p r) q :=
        (hcd_pr.of_le (by simp)).differentiableAt one_ne_zero
      have hcurve : ∀ t : Fin 3,
          HasDerivAt (fun s : ℝ => (q₀ + L.mulVec (x + s • basisVec3 c)) t) (L t c) 0 := by
        intro t
        have hlin : (fun s : ℝ => (q₀ + L.mulVec (x + s • basisVec3 c)) t) =
            fun s : ℝ => q t + s * L t c := by
          ext s
          dsimp [q]
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
            basisVec3, Fin.sum_univ_three]
          fin_cases c <;> simp <;> ring
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (L t c)).const_add (q t)
      have h0_eq : q₀ + L.mulVec (x + (0 : ℝ) • basisVec3 c) = q := by
        simp [q]
      rw [← h0_eq] at hdiff_pr
      have hd := hasDerivAt_comp_vec3 hdiff_pr hcurve
      rw [h0_eq] at hd
      exact hd.congr_deriv (by unfold dirDeriv3; rfl)
    have hsum_hd :
        HasDerivAt (fun s : ℝ => h_L (x + s • basisVec3 c) a b)
          (∑ p : Fin 3, ∑ r : Fin 3,
            L p a * (∑ t : Fin 3, L t c * pderiv3 t (fun z => h z p r) q) * L r b) 0 := by
      have hfn : (fun s : ℝ => h_L (x + s • basisVec3 c) a b) =
          fun s : ℝ => ∑ p : Fin 3, ∑ r : Fin 3,
            L p a * h (q₀ + L.mulVec (x + s • basisVec3 c)) p r * L r b := by
        ext s
        dsimp [h_L]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        ring
      rw [hfn]
      exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun r _ =>
        ((hcomp_diff p r).const_mul (L p a)).mul_const (L r b)
    have hp_eq : pderiv3 c (fun y => h_L y a b) x =
        ∑ p : Fin 3, ∑ r : Fin 3,
          L p a * (∑ t : Fin 3, L t c * pderiv3 t (fun z => h z p r) q) * L r b := by
      unfold pderiv3
      have hline : ∀ i : Fin 3,
          HasDerivAt (fun s : ℝ => (x + s • basisVec3 c) i) (basisVec3 c i) 0 := fun i => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec3 c i)).const_add (x i)
      have hdiff_hL : DifferentiableAt ℝ (fun y => h_L y a b) x := by
        have hcd_hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h_L y a b) U_x := by
          have : (fun y => h_L y a b) =
              fun y => ∑ p : Fin 3, ∑ r : Fin 3, L p a * h (q₀ + L.mulVec y) p r * L r b := by
            ext y; dsimp [h_L]
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
          rw [this]
          exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun r _ =>
            (contDiffOn_const.mul ((hh_cd p r).comp hφ_cd.contDiffOn fun y hy => hy)).mul
              contDiffOn_const
        exact ((hcd_hL.contDiffAt (hU_x.mem_nhds hx_Ux)).of_le (by simp)).differentiableAt
          one_ne_zero
      have h0x : x + (0 : ℝ) • basisVec3 c = x := by simp
      rw [← h0x] at hdiff_hL
      have hcomp := hasDerivAt_comp_vec3 hdiff_hL hline
      rw [h0x] at hcomp
      have hdir_eq : dirDeriv3 (fun y => h_L y a b) x (basisVec3 c) =
          fderiv ℝ (fun y => h_L y a b) x (basisVec3 c) := by
        rw [fderiv_apply_eq_sum_pderiv3]; rfl
      rw [hdir_eq] at hcomp
      exact hcomp.unique hsum_hd
    rw [hp_eq]
    simp only [Fin.sum_univ_three]; ring
  let w₁ : Vec3 := fun k => ∑ a : Fin 3, ∑ b : Fin 3, christoffel3 h_L x k a b * v a * v b
  let w₂ : Vec3 := L⁻¹.mulVec fun m =>
    ∑ r : Fin 3, ∑ t : Fin 3, christoffel3 h q m r t * (L.mulVec v r) * (L.mulVec v t)
  suffices hw_eq : w₁ = w₂ by
    rw [show (fun k => ∑ a : Fin 3, ∑ b : Fin 3, christoffel3 h_L x k a b * v a * v b) = w₁ from rfl,
      hw_eq]
    dsimp [w₂]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec]
  have hmul_eq : (h_L x).mulVec w₁ = (h_L x).mulVec w₂ := by
    have hlow_q : ∀ p r t : Fin 3,
        (∑ m : Fin 3, h q p m * christoffel3 h q m r t) =
          (1 / 2 : ℝ) *
            (pderiv3 r (fun z => h z t p) q +
             pderiv3 t (fun z => h z r p) q -
             pderiv3 p (fun z => h z r t) q) := by
      intro p r t
      have hH_inv : ∀ i j : Fin 3,
          (∑ m : Fin 3, h q i m * (h q)⁻¹ m j) = if i = j then 1 else 0 := fun i j => by
        have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h q) (hh_det q hq)) i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      unfold christoffel3
      have hrw :
          (∑ m : Fin 3, h q p m *
            ((1 / 2 : ℝ) * ∑ s : Fin 3, (h q)⁻¹ m s *
              (pderiv3 r (fun z => h z t s) q +
               pderiv3 t (fun z => h z r s) q -
               pderiv3 s (fun z => h z r t) q))) =
          (1 / 2 : ℝ) * ∑ s : Fin 3, (∑ m : Fin 3, h q p m * (h q)⁻¹ m s) *
            (pderiv3 r (fun z => h z t s) q +
             pderiv3 t (fun z => h z r s) q -
             pderiv3 s (fun z => h z r t) q) := by
        simp only [Fin.sum_univ_three]; ring
      rw [hrw]; simp [hH_inv]
    have hlow_x : ∀ c a b : Fin 3,
        (∑ k : Fin 3, h_L x c k * christoffel3 h_L x k a b) =
          (1 / 2 : ℝ) *
            (pderiv3 a (fun y => h_L y b c) x +
             pderiv3 b (fun y => h_L y a c) x -
             pderiv3 c (fun y => h_L y a b) x) := by
      intro c a b
      have hH_inv : ∀ i j : Fin 3,
          (∑ k : Fin 3, h_L x i k * (h_L x)⁻¹ k j) = if i = j then 1 else 0 := fun i j => by
        have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h_L x) hhL_det_x) i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      unfold christoffel3
      have hrw :
          (∑ k : Fin 3, h_L x c k *
            ((1 / 2 : ℝ) * ∑ s : Fin 3, (h_L x)⁻¹ k s *
              (pderiv3 a (fun y => h_L y b s) x +
               pderiv3 b (fun y => h_L y a s) x -
               pderiv3 s (fun y => h_L y a b) x))) =
          (1 / 2 : ℝ) * ∑ s : Fin 3, (∑ k : Fin 3, h_L x c k * (h_L x)⁻¹ k s) *
            (pderiv3 a (fun y => h_L y b s) x +
             pderiv3 b (fun y => h_L y a s) x -
             pderiv3 s (fun y => h_L y a b) x) := by
        simp only [Fin.sum_univ_three]; ring
      rw [hrw]; simp [hH_inv]
    ext c
    have hlhs : (h_L x).mulVec w₁ c =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (∑ k : Fin 3, h_L x c k * christoffel3 h_L x k a b) * v a * v b := by
      dsimp [w₁]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hrhs_mat : (h_L x).mulVec w₂ =
        L.transpose.mulVec ((h q).mulVec fun m =>
          ∑ r : Fin 3, ∑ t : Fin 3, christoffel3 h q m r t * (L.mulVec v r) * (L.mulVec v t)) := by
      dsimp [h_L, w₂]
      change ((L.transpose * h q * L) *ᵥ (L⁻¹ *ᵥ _)) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (L.transpose * h q) L L⁻¹,
        Matrix.mul_nonsing_inv L hL, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hrhs : (h_L x).mulVec w₂ c =
        ∑ p : Fin 3, L p c *
          ∑ r : Fin 3, ∑ t : Fin 3,
            (∑ m : Fin 3, h q p m * christoffel3 h q m r t) * (L.mulVec v r) * (L.mulVec v t) := by
      rw [hrhs_mat]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [hlhs, hrhs]
    simp_rw [hlow_x, hpderiv_hL, hlow_q]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have := congr_arg (h_L x)⁻¹.mulVec hmul_eq
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (h_L x) hhL_det_x, Matrix.one_mulVec, Matrix.one_mulVec] at this

/-! ### 3. Positive local Euclidean reach, Killing boundary jets, and semiconvex graphs (§4.2) -/

/-- Disjointness `H ∩ extDomain3 S P H = ∅` for every `H ⊆ collarH0 S P`. -/
lemma disjoint_extDomain3_of_subset_collarH0
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {H : Set Vec3} (hH : H ⊆ collarH0 S P) :
    ∀ q ∈ H, q ∉ extDomain3 S P H := by
  intro q hqH hqW
  rcases hqW with hCp | ⟨⟨_, hnotH⟩, _⟩
  · exact (hH hqH).2 hCp
  · exact hnotH hqH

/-- **Compact Orbit Containment near `∂H ∩ S.openErgoregion3`** (Radu `(4.15)`):
for any `(H, Z, Φ) ∈ ℱ` and `q₀ ∈ frontier H ∩ S.openErgoregion3`, there exist an open neighborhood
`U_amb ⊆ S.openErgoregion3` of `q₀` and a compact subset `K_orb ⊆ S.openErgoregion3` such that
`U_amb \ H = U_amb ∩ extDomain3 S P H` and every `p ∈ U_amb \ H` has complete `Φ`-orbit projecting
into `K_orb` (and into `extDomain3 S P H ∩ S.openErgoregion3`). -/
lemma maximal_ext_orbit_in_compact_ergoregion
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3) :
    ∃ (U_amb K_orb : Set Vec3),
      IsOpen U_amb ∧ q₀ ∈ U_amb ∧ U_amb ⊆ S.openErgoregion3 ∧
      IsCompact K_orb ∧ K_orb ⊆ S.openErgoregion3 ∧
      U_amb \ H = U_amb ∩ extDomain3 S P H ∧
      ∀ p ∈ U_amb \ H, ∀ θ : ℝ,
        spatialProj4 (Φ θ (spacetimePoint4 0 p)) ∈ K_orb ∩ extDomain3 S P H ∧
        ∀ α : ℝ,
          spatialProj4 (Φ α (spacetimePoint4 0 (spatialProj4 (Φ θ (spacetimePoint4 0 p))))) ∈
            K_orb := by
  have hq₀_H : q₀ ∈ H := by
    rw [← hfam.H_compact.isClosed.closure_eq]
    exact hq₀.1.1
  have hq₀_not_clCm : q₀ ∉ closure P.C_minus := by
    intro hcl
    exact (hfam.H_sub_H0 hq₀_H).2 (P.closure_C_minus_sub ⟨hcl, hq₀.2.1⟩)
  let g₀ : ℝ := killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀)
  have hg₀_pos : 0 < g₀ := hq₀.2.2
  have hgTT_cont_Ω : ContinuousOn
      (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) S.Ω₃ := by
    have : (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) =
        fun q : Vec3 => S.g (spacetimePoint4 0 q) 0 0 := by
      ext q; exact S.killingNorm_stationary_eq_g00 _
    rw [this]
    exact (S.vacuum.smooth 0 0).continuousOn.comp
      (contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr hq
  let U_g : Set Vec3 :=
    {q ∈ S.openErgoregion3 | g₀ / 2 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}
  have hUg_open : IsOpen U_g := by
    have hcont_erg : ContinuousOn
        (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) S.openErgoregion3 :=
      hgTT_cont_Ω.mono fun q hq => S.Q_sub_Ω₃ hq.1
    exact hcont_erg.isOpen_inter_preimage S.isOpen_openErgoregion3 isOpen_Ioi
  let U_amb : Set Vec3 := U_g \ closure P.C_minus
  have hU_amb_open : IsOpen U_amb := hUg_open.sdiff isClosed_closure
  have hq₀_Uamb : q₀ ∈ U_amb := ⟨⟨hq₀.2, half_lt_self hg₀_pos⟩, hq₀_not_clCm⟩
  have hU_amb_erg : U_amb ⊆ S.openErgoregion3 := fun _ hq => hq.1.1
  have hU_amb_sdiff : U_amb \ H = U_amb ∩ extDomain3 S P H := by
    ext q
    constructor
    · rintro ⟨⟨⟨hq_erg, hq_g⟩, hnot_cl⟩, hnotH⟩
      refine ⟨⟨⟨hq_erg, hq_g⟩, hnot_cl⟩, Or.inr ⟨⟨⟨⟨hq_erg.1, le_of_lt hq_erg.2⟩,
        fun hCm => hnot_cl (subset_closure hCm)⟩, hnotH⟩, hq_erg⟩⟩
    · rintro ⟨hqU, hqW⟩
      exact ⟨hqU, fun hqH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 q hqH hqW⟩
  let K_orb : Set Vec3 :=
    collarD0 S P ∩
      {q : Vec3 | g₀ / 2 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}
  have hK_orb_cpt : IsCompact K_orb := by
    have hK_sub_Ω : collarD0 S P ⊆ S.Ω₃ := fun q hq => S.Q_sub_Ω₃ hq.1.1
    have hcont_D0 : ContinuousOn
        (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) (collarD0 S P) :=
      hgTT_cont_Ω.mono hK_sub_Ω
    -- Extract closedness of `K_orb` inside compact `collarD0 S P`
    refine (isCompact_collarD0 S P).of_isClosed_subset ?_ inter_subset_left
    have hD0_closed : IsClosed (collarD0 S P) := (isCompact_collarD0 S P).isClosed
    rw [isClosed_iff_clusterPt]
    intro q hcl
    have hq_D0 : q ∈ collarD0 S P :=
      hD0_closed.closure_subset (mem_closure_iff_clusterPt.mpr (hcl.mono (Filter.principal_mono.mpr inter_subset_left)))
    refine ⟨hq_D0, ?_⟩
    have hne : (𝓝 q ⊓ 𝓟 K_orb).NeBot := hcl
    have ht1 : Tendsto (fun z => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 z))
        (𝓝 q ⊓ 𝓟 K_orb) (𝓝 (killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q))) := by
      have hcw := (hcont_D0 q hq_D0).tendsto
      exact hcw.mono_left (inf_le_inf_left (𝓝 q) (Filter.principal_mono.mpr inter_subset_left))
    exact ge_of_tendsto ht1 (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ hz => hz.2))
  have hK_orb_erg : K_orb ⊆ S.openErgoregion3 := by
    rintro q ⟨⟨⟨hqQ, _⟩, _⟩, hq_ge⟩
    exact ⟨hqQ, lt_of_lt_of_le (half_pos hg₀_pos) hq_ge⟩
  -- Orbit invariance of `killingNorm4 stationaryVec4 S.g` and non-entry into `P.C_minus`
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hUW_open : IsOpen (stationaryCylinder4 (extDomain3 S P H)) :=
    isOpen_stationaryCylinder4 hadm.W_open
  have hUW_sub_Ω : stationaryCylinder4 (extDomain3 S P H) ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx)
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hgTT_orb_eq : ∀ q ∈ extDomain3 S P H, ∀ θ : ℝ,
      killingNorm4 stationaryVec4 S.g
        (spacetimePoint4 0 (spatialProj4 (Φ θ (spacetimePoint4 0 q)))) =
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) := by
    intro q hqW θ
    have hxW : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    let y : Vec4 := Φ θ (spacetimePoint4 0 q)
    have hyW : y ∈ stationaryCylinder4 (extDomain3 S P H) := hpflow.flow_maps θ _ hxW
    have hpushT :=
      (hpflow.pushforward_and_norm_const hgΩ hUW_open hUW_sub_Ω).2.1 θ _ hxW
    have hisom :=
      hpflow.isometry hgΩ hUW_open hUW_sub_Ω θ hxW
        (stationaryVec4 (spacetimePoint4 0 q)) (stationaryVec4 (spacetimePoint4 0 q))
    rw [hpushT] at hisom
    have hy_Ω : spatialProj4 y ∈ S.Ω₃ := S.Q_sub_Ω₃ (hadm.W_sub_Q hyW)
    have hstat := S.killingNorm_stationary_spacetimePoint4_eq hy_Ω (y 0)
    rw [spacetimePoint4_eta] at hstat
    unfold killingNorm4 quadForm4 at hstat ⊢
    linarith
  have hnot_Cm_orb : ∀ p ∈ extDomain3 S P H, p ∉ P.C_minus → ∀ θ : ℝ,
      spatialProj4 (Φ θ (spacetimePoint4 0 p)) ∉ P.C_minus := by
    intro p hpW hp_notCm θ hCm
    let x₀ : Vec4 := spacetimePoint4 0 p
    have hx₀W : x₀ ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr hpW
    let y : Vec4 := Φ θ x₀
    have hyW : y ∈ stationaryCylinder4 (extDomain3 S P H) := hpflow.flow_maps θ x₀ hx₀W
    let q_θ : Vec3 := spatialProj4 y
    have hq_Cp : q_θ ∈ P.C_plus :=
      P.closure_C_minus_sub ⟨subset_closure hCm, hadm.W_sub_Q hyW⟩
    have hy_inter : y ∈ stationaryCylinder4 P.C_plus ∩ stationaryCylinder4 (extDomain3 S P H) :=
      ⟨hq_Cp, hyW⟩
    have hinter_eq := periodic_killing_flow_eq_on_inter4
      (isOpen_stationaryCylinder4 P.C_plus_open) hUW_open
      P.periodic_C_plus_flow.toIsPeriodicKillingFlow4 hpflow
      (fun z hz => (hfam.agrees_on_C_plus z hz.1).symm)
      y hy_inter (-θ)
    have hback_Φ : Φ (-θ) y = x₀ := by
      dsimp [y]
      rw [← hpflow.flow_add (-θ) θ x₀ hx₀W, neg_add_cancel, hpflow.flow_zero x₀ hx₀W]
    have hcol_back : S.Φ_col (-θ) y = x₀ := hinter_eq.1.trans hback_Φ
    have hy_decomp : y = stationaryFlow4 (y 0) (spacetimePoint4 0 q_θ) := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    have hq_θ_Cp : spacetimePoint4 0 q_θ ∈ stationaryCylinder4 P.C_plus :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q_θ).mpr hq_Cp
    have hcol_stat :=
      P.periodic_C_plus_flow.flow_stationary (-θ) (y 0) (spacetimePoint4 0 q_θ) hq_θ_Cp
    rw [← hy_decomp, hcol_back] at hcol_stat
    have hp_eq : p = S.spatialFlow3 (-θ) q_θ := by
      have hproj := congr_arg spatialProj4 hcol_stat
      have h1 : spatialProj4 x₀ = p := rfl
      have h2 : spatialProj4 (stationaryFlow4 (y 0) (S.Φ_col (-θ) (spacetimePoint4 0 q_θ))) =
          S.spatialFlow3 (-θ) q_θ := rfl
      rwa [h1, h2] at hproj
    exact hp_notCm (hp_eq ▸ P.C_minus_flow_invariant (-θ) q_θ hCm)
  have horb_K : ∀ p ∈ U_amb \ H, ∀ θ : ℝ,
      spatialProj4 (Φ θ (spacetimePoint4 0 p)) ∈ K_orb ∩ extDomain3 S P H := by
    intro p hp θ
    have hp_inter : p ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
    have hpW : p ∈ extDomain3 S P H := hp_inter.2
    have hp_notCm : p ∉ P.C_minus := fun hCm => hp.1.2 (subset_closure hCm)
    have hx₀W : spacetimePoint4 0 p ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr hpW
    let q_θ : Vec3 := spatialProj4 (Φ θ (spacetimePoint4 0 p))
    have hq_W : q_θ ∈ extDomain3 S P H := hpflow.flow_maps θ _ hx₀W
    have hq_g : g₀ / 2 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_θ) := by
      rw [hgTT_orb_eq p hpW θ]
      exact le_of_lt hp.1.1.2
    have hq_D0 : q_θ ∈ collarD0 S P :=
      ⟨⟨hadm.W_sub_Q hq_W, le_trans (le_of_lt (half_pos hg₀_pos)) hq_g⟩,
        hnot_Cm_orb p hpW hp_notCm θ⟩
    exact ⟨⟨hq_D0, hq_g⟩, hq_W⟩
  refine ⟨U_amb, K_orb, hU_amb_open, hq₀_Uamb, hU_amb_erg, hK_orb_cpt, hK_orb_erg,
    hU_amb_sdiff, fun p hp θ => ⟨horb_K p hp θ, fun α => ?_⟩⟩
  -- Shifting along the same `Φ`-orbit changes only the stationary `x⁰` coordinate
  have hp_inter' : p ∈ U_amb ∩ extDomain3 S P H := by rwa [hU_amb_sdiff] at hp
  have hpW : p ∈ extDomain3 S P H := hp_inter'.2
  have hx₀W : spacetimePoint4 0 p ∈ stationaryCylinder4 (extDomain3 S P H) :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr hpW
  let y : Vec4 := Φ θ (spacetimePoint4 0 p)
  have hyW : y ∈ stationaryCylinder4 (extDomain3 S P H) := hpflow.flow_maps θ _ hx₀W
  let q_θ : Vec3 := spatialProj4 y
  have hqθ_W : spacetimePoint4 0 q_θ ∈ stationaryCylinder4 (extDomain3 S P H) :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 q_θ).mpr hyW
  have hy_eq : stationaryFlow4 (y 0) (spacetimePoint4 0 q_θ) = y := by
    ext μ; fin_cases μ
    · simp [stationaryFlow4, spacetimePoint4]
    · rfl
    · rfl
    · rfl
  have hstat := hpflow.flow_stationary α (y 0) (spacetimePoint4 0 q_θ) hqθ_W
  rw [hy_eq] at hstat
  have hproj_eq :
      spatialProj4 (Φ α (spacetimePoint4 0 q_θ)) =
        spatialProj4 (Φ (α + θ) (spacetimePoint4 0 p)) := by
    have h1 : spatialProj4 (stationaryFlow4 (y 0) (Φ α (spacetimePoint4 0 q_θ))) =
        spatialProj4 (Φ α (spacetimePoint4 0 q_θ)) := rfl
    rw [← h1, ← hstat]
    dsimp [y]
    rw [← hpflow.flow_add α θ _ hx₀W]
  rw [hproj_eq]
  exact (horb_K p hp (α + θ)).1

set_option maxHeartbeats 1200000 in
/-- **Unit `h_L`-Timelike Orbit Flow and Ball-Boundary Limit Estimates** (Radu `(4.16)–(4.20)`
and `(4.33)–(4.34)`):
in any invertible affine-linear chart `φ_L(x) = q₀ + L *ᵥ x` around `q₀ ∈ frontier H ∩
S.openErgoregion3`, the pulled-back unit `h_L`-timelike generator `V_L(x) = L⁻¹ *ᵥ (ρ⁻¹ • Z₃)(φ_L x)`
satisfies uniform `C¹` bounds (and `∂_j ρ / ρ` satisfies uniform `C⁰` bounds) on
`{y | φ_L y ∈ U_amb} \ H_L`, and on every open Euclidean ball
`euclidBall3 c R ⊆ euclidBall3 0 (2 * r₀) \ H_L` its flow extends continuously to boundary curves
`p_flow(t) ∈ H_L` with explicit quadratic Taylor bound `‖p_flow(t) - (p + t • V_p)‖ ≤ 6 C₁² t²`
for `|t| ≤ r₀ / (2 C₁)` and tangency `(c - p) · V_p = 0`. -/
lemma maximal_ext_unit_flow_and_ball_limits
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det) :
    let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
    let H_L : Set Vec3 := {x : Vec3 | φ_L x ∈ H}
    let h_L : Sym2Field3 := fun x => L.transpose * quotientMetric3 S (φ_L x) * L
    let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
    let ρ : Vec3 → ℝ := fun q =>
      Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    let V_unit : VecField3 := fun q => (ρ q)⁻¹ • Z₃ q
    let V_L : VecField3 := fun x => L⁻¹.mulVec (V_unit (φ_L x))
    ∃ (U_amb : Set Vec3) (r_amb C₁ : ℝ),
      IsOpen U_amb ∧ q₀ ∈ U_amb ∧ U_amb ⊆ S.openErgoregion3 ∧
      U_amb \ H = U_amb ∩ extDomain3 S P H ∧
      0 < r_amb ∧ 1 ≤ C₁ ∧
      euclidClosedBall3 0 (4 * r_amb) ⊆ {x : Vec3 | φ_L x ∈ U_amb} ∧
      (∀ x ∈ {y : Vec3 | φ_L y ∈ U_amb} \ H_L,
        euclidSqFin 3 (V_L x) ≤ C₁ ^ 2 ∧
        (∀ i j : Fin 3, |pderiv3 j (fun y => V_L y i) x| ≤ C₁) ∧
        (∀ j : Fin 3, |pderiv3 j ρ (φ_L x) / ρ (φ_L x)| ≤ C₁) ∧
        quadForm3 (h_L x) (V_L x) = -1) ∧
      (∀ {r₀ : ℝ}, 0 < r₀ → r₀ ≤ r_amb →
        ∀ {c : Vec3} {R : ℝ}, 0 < R →
          euclidBall3 c R ⊆ euclidBall3 0 (2 * r₀) \ H_L →
          (∀ x ∈ euclidBall3 c R, ∀ y ∈ euclidBall3 c R,
            euclidNorm3 (V_L y - V_L x) ≤ 6 * C₁ * euclidNorm3 (y - x)) ∧
          (∀ p ∈ H_L, euclidNorm3 (p - c) = R →
            ∃ (V_p : Vec3) (p_flow : ℝ → Vec3),
              (∀ z_seq : ℕ → Vec3,
                (∀ k : ℕ, z_seq k ∈ euclidBall3 c R) →
                Tendsto z_seq atTop (𝓝 p) →
                Tendsto (fun k => V_L (z_seq k)) atTop (𝓝 V_p)) ∧
              euclidSqFin 3 V_p ≤ C₁ ^ 2 ∧
              quadForm3 (h_L p) V_p = -1 ∧
              p_flow 0 = p ∧
              (∀ t₁ t₂ : ℝ, euclidNorm3 (p_flow t₂ - p_flow t₁) ≤ 2 * C₁ * |t₂ - t₁|) ∧
              (∀ t : ℝ, |t| ≤ r₀ / (2 * C₁) →
                p_flow t ∈ H_L ∧
                euclidNorm3 (p_flow t - (p + t • V_p)) ≤ 6 * C₁ ^ 2 * t ^ 2) ∧
              euclidDot3 (c - p) V_p = 0)) := by
  intro φ_L H_L h_L Z₃ ρ V_unit V_L
  obtain ⟨U_amb, K_orb, hU_amb_open, hq₀_Uamb, hU_amb_erg, hK_orb_cpt, hK_orb_erg,
    hU_amb_sdiff, horb_K⟩ := maximal_ext_orbit_in_compact_ergoregion hfam hq₀
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  obtain ⟨C_K, hC_K_ge, hC_K_est⟩ :=
    admissible_ext_complete_orbit_C1_bound S P hK_orb_cpt hK_orb_erg
  obtain ⟨hρ_cd, hρ_props, _, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  let W_plus : Set Vec3 := extDomain3 S P H ∩ S.openErgoregion3
  have hW_plus_open : IsOpen W_plus := hadm.W_open.inter S.isOpen_openErgoregion3
  have hUW_open : IsOpen (stationaryCylinder4 (extDomain3 S P H)) :=
    isOpen_stationaryCylinder4 hadm.W_open
  have hUW_sub_Ω : stationaryCylinder4 (extDomain3 S P H) ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx)
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_L := by
    refine contDiff_const.add (contDiff_pi.mpr fun i => ?_)
    have hfn : (fun y : Vec3 => (L.mulVec y) i) =
        fun y : Vec3 => ∑ j : Fin 3, L i j * coordCLM3 j y := by
      ext y; simp [Matrix.mulVec, dotProduct, coordCLM3]
    rw [hfn]
    exact ContDiff.sum fun j _ => contDiff_const.mul (coordCLM3 j).contDiff
  let U_L : Set Vec3 := {x : Vec3 | φ_L x ∈ U_amb}
  have hU_L_open : IsOpen U_L := hU_amb_open.preimage hφ_cd.continuous
  have h0_UL : (0 : Vec3) ∈ U_L := by
    show q₀ + L.mulVec 0 ∈ U_amb
    rw [Matrix.mulVec_zero, add_zero]; exact hq₀_Uamb
  obtain ⟨r_U0, hr_U0, hball_UL⟩ := Metric.isOpen_iff.mp hU_L_open 0 h0_UL
  let r_amb : ℝ := r_U0 / 8
  have hr_amb_pos : 0 < r_amb := by dsimp [r_amb]; positivity
  have h4r_sub_UL : euclidClosedBall3 0 (4 * r_amb) ⊆ U_L := by
    intro x hx
    apply hball_UL
    rw [mem_ball, dist_eq_norm, sub_zero]
    have h1 := norm_pi_le_euclidNorm3 x
    have h2 : euclidNorm3 x ≤ 4 * r_amb := by
      simpa using (mem_euclidClosedBall3_iff_norm (by positivity)).mp hx
    dsimp [r_amb] at h2; linarith
  -- Stationarity `Z (s, q) = Z (0, q)` on `extDomain3 S P H`
  have hZ_stat : ∀ q ∈ extDomain3 S P H, ∀ s : ℝ,
      Z (spacetimePoint4 s q) = Z (spacetimePoint4 0 q) := by
    intro q hqW s
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    have hx_s : spacetimePoint4 s q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ s q).mpr hqW
    have hsf_eq : stationaryFlow4 s (spacetimePoint4 0 q) = spacetimePoint4 s q := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext μ
    rw [← hpflow.flow_generator _ hx_s μ, ← hpflow.flow_generator _ hx0 μ, ← hsf_eq]
    have hfn : (fun θ => Φ θ (stationaryFlow4 s (spacetimePoint4 0 q)) μ) =
        fun θ => stationaryFlow4 s (Φ θ (spacetimePoint4 0 q)) μ := by
      ext θ; rw [hpflow.flow_stationary θ s _ hx0]
    rw [hfn]
    fin_cases μ
    · change deriv (fun θ => Φ θ (spacetimePoint4 0 q) 0 + s) 0 = _
      exact deriv_add_const s
    · rfl
    · rfl
    · rfl
  -- Spatial `Φ₃` flow on `W_plus`: `Φ₃ θ q ∈ W_plus`, `(d/dθ) Φ₃ θ q = Z₃ (Φ₃ θ q)`, and `ρ(Φ₃ θ q) = ρ q`
  let Φ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ θ (spacetimePoint4 0 q))
  have hΦ₃_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Φ₃ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ W_plus) := by
    refine contDiffOn_pi.mpr fun i => ?_
    have harg : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2)) :=
      contDiff_fst.prodMk (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_snd))
    exact (hpflow.flow_smooth i.succ).comp harg.contDiffOn fun p hp =>
      ⟨trivial, (mem_stationaryCylinder4_spacetimePoint4 _ 0 p.2).mpr hp.2.1⟩
  have hΦ₃_in_Wplus_and_ρ : ∀ q ∈ W_plus, ∀ θ : ℝ,
      Φ₃ θ q ∈ W_plus ∧ ρ (Φ₃ θ q) = ρ q ∧
      (∀ i : Fin 3, HasDerivAt (fun s => Φ₃ s q i) (Z₃ (Φ₃ θ q) i) θ) := by
    intro q ⟨hqW, hq_erg⟩ θ
    let x₀ : Vec4 := spacetimePoint4 0 q
    have hx₀W : x₀ ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    let y : Vec4 := Φ θ x₀
    have hyW : y ∈ stationaryCylinder4 (extDomain3 S P H) := hpflow.flow_maps θ x₀ hx₀W
    let q_θ : Vec3 := Φ₃ θ q
    have hqθ_W : q_θ ∈ extDomain3 S P H := hyW
    have hpush := hpflow.pushforward_and_norm_const hgΩ hUW_open hUW_sub_Ω
    have hpushZ := hpush.1 θ x₀ hx₀W
    have hpushT := hpush.2.1 θ x₀ hx₀W
    have hisomTT := hpflow.isometry hgΩ hUW_open hUW_sub_Ω θ hx₀W
      (stationaryVec4 x₀) (stationaryVec4 x₀)
    have hisomZZ := hpflow.isometry hgΩ hUW_open hUW_sub_Ω θ hx₀W (Z x₀) (Z x₀)
    have hisomTZ := hpflow.isometry hgΩ hUW_open hUW_sub_Ω θ hx₀W (stationaryVec4 x₀) (Z x₀)
    rw [hpushT] at hisomTT hisomTZ
    rw [hpushZ] at hisomZZ hisomTZ
    have hqθ_Ω : q_θ ∈ S.Ω₃ := S.Q_sub_Ω₃ (hadm.W_sub_Q hyW)
    have hg_shift : S.g y = S.g (spacetimePoint4 0 q_θ) := by
      conv_lhs => rw [← spacetimePoint4_eta y, S.metric_spacetimePoint4_eq hqθ_Ω]
    have hZ_shift : Z y = Z (spacetimePoint4 0 q_θ) := by
      have : y = spacetimePoint4 (y 0) q_θ := (spacetimePoint4_eta y).symm
      rw [this]; exact hZ_stat q_θ hqθ_W (y 0)
    have hT_shift : stationaryVec4 y = stationaryVec4 (spacetimePoint4 0 q_θ) := rfl
    have hgTT_eq : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_θ) =
        killingNorm4 stationaryVec4 S.g x₀ := by
      unfold killingNorm4 quadForm4
      rw [← hg_shift, ← hT_shift]; exact hisomTT
    have hqθ_erg : q_θ ∈ S.openErgoregion3 :=
      ⟨hadm.W_sub_Q hqθ_W, by rw [hgTT_eq]; exact hq_erg.2⟩
    have horb_eq : orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q_θ) =
        orbitAreaInvariant4 stationaryVec4 Z S.g x₀ := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4
      rw [← hg_shift, ← hZ_shift, ← hT_shift, hisomTZ, hisomTT, hisomZZ]
    have hρ_eq : ρ q_θ = ρ q := by dsimp [ρ]; rw [horb_eq]
    have hhd : ∀ i : Fin 3, HasDerivAt (fun s => Φ₃ s q i) (Z₃ q_θ i) θ := by
      intro i
      have h1 := hpflow.hasDerivAt_flow hUW_open hx₀W θ i.succ
      have hZi : Z y i.succ = Z₃ q_θ i := by
        dsimp [Z₃, spatialProj4]; rw [← hZ_shift]
      rwa [hZi] at h1
    exact ⟨⟨hqθ_W, hqθ_erg⟩, hρ_eq, hhd⟩
  -- Smoothness of `Z₃` and `V_unit` on `W_plus`, and `V_L`, `Ψ_V` on `W_L`
  have hZ₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z₃ W_plus := by
    refine contDiffOn_pi.mpr fun i => ?_
    exact (hpflow.killing.smooth i.succ).comp
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq.1
  have hV_unit_cd : ContDiffOn ℝ (⊤ : ℕ∞) V_unit W_plus := by
    refine contDiffOn_pi.mpr fun i => ?_
    have hinv_ρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (ρ q)⁻¹) W_plus :=
      hρ_cd.inv fun q hq => ne_of_gt (hρ_props q hq).1
    exact hinv_ρ.mul (((coordCLM3 i).contDiff).comp_contDiffOn hZ₃_cd)
  let W_L : Set Vec3 := {x : Vec3 | φ_L x ∈ W_plus}
  have hW_L_open : IsOpen W_L := hW_plus_open.preimage hφ_cd.continuous
  have hUL_sdiff_sub_WL : U_L \ H_L ⊆ W_L := by
    intro x ⟨hxU, hxnotH⟩
    have hq_sdiff : φ_L x ∈ U_amb \ H := ⟨hxU, hxnotH⟩
    have hq_W : φ_L x ∈ extDomain3 S P H := (by rwa [hU_amb_sdiff] at hq_sdiff : _ ∈ U_amb ∩ _).2
    exact ⟨hq_W, hU_amb_erg hxU⟩
  have hHL_disj_WL : ∀ x ∈ H_L, x ∉ W_L := fun x hxH hxW =>
    disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 (φ_L x) hxH hxW.1
  have hVL_cd : ContDiffOn ℝ (⊤ : ℕ∞) V_L W_L := by
    refine contDiffOn_pi.mpr fun i => ?_
    have : (fun x => V_L x i) = fun x => ∑ j : Fin 3, L⁻¹ i j * V_unit (φ_L x) j := by
      ext x; dsimp [V_L]; simp [Matrix.mulVec, dotProduct]
    rw [this]
    exact ContDiffOn.sum fun j _ =>
      contDiffOn_const.mul
        ((((coordCLM3 j).contDiff).comp_contDiffOn hV_unit_cd).comp hφ_cd.contDiffOn fun x hx => hx)
  -- Matrix operator bound for `L` and `L⁻¹`, and uniform constant `C₁`
  let M_mat : ℝ :=
    (∑ i : Fin 3, ∑ j : Fin 3, |L i j|) + (∑ i : Fin 3, ∑ j : Fin 3, |L⁻¹ i j|) + 1
  have hM_mat_ge : 1 ≤ M_mat := by
    dsimp [M_mat]
    have h1 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L⁻¹ i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let C₁ : ℝ := 9 * M_mat ^ 2 * C_K
  have hC₁_ge : 1 ≤ C₁ := by
    dsimp [C₁]; nlinarith [hM_mat_ge, hC_K_ge]
  -- Pointwise bounds on `V_L` at any `x ∈ W_L` whose `Φ₃`-orbit stays in `K_orb`
  have hVL_est_of_orb : ∀ x ∈ W_L,
      (∀ θ : ℝ, Φ₃ θ (φ_L x) ∈ K_orb) →
      euclidSqFin 3 (V_L x) ≤ C₁ ^ 2 ∧
      (∀ i j : Fin 3, |pderiv3 j (fun y => V_L y i) x| ≤ C₁) ∧
      (∀ j : Fin 3, |pderiv3 j ρ (φ_L x) / ρ (φ_L x)| ≤ C₁) ∧
      quadForm3 (h_L x) (V_L x) = -1 := by
    intro x hxW horb_x
    let q : Vec3 := φ_L x
    obtain ⟨hV_sq_K, hV_pd_K, _, hρ_pd_K⟩ := hC_K_est hadm q hxW.1 horb_x
    have hV_comp_le : ∀ m : Fin 3, |V_unit q m| ≤ C_K := fun m => by
      have h1 := (norm_le_pi_norm (V_unit q) m).trans (norm_pi_le_euclidNorm3 _)
      have h2 : euclidNorm3 (V_unit q) ≤ C_K := by
        rw [euclidNorm3_eq_sqrt]
        exact (Real.sqrt_le_sqrt hV_sq_K).trans_eq (Real.sqrt_sq (by linarith [hC_K_ge]))
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hLinv_entry : ∀ a b : Fin 3, |L⁻¹ a b| ≤ M_mat := fun a b => by
      have h1 : |L⁻¹ a b| ≤ ∑ c : Fin 3, |L⁻¹ a c| :=
        Finset.single_le_sum (f := fun c : Fin 3 => |L⁻¹ a c|)
          (fun _ _ => abs_nonneg _) (mem_univ b)
      have h2 : (∑ c : Fin 3, |L⁻¹ a c|) ≤ ∑ r : Fin 3, ∑ c : Fin 3, |L⁻¹ r c| :=
        Finset.single_le_sum (f := fun r : Fin 3 => ∑ c : Fin 3, |L⁻¹ r c|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
      have h3 : 0 ≤ ∑ r : Fin 3, ∑ c : Fin 3, |L r c| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp [M_mat]; linarith
    have hL_entry : ∀ a b : Fin 3, |L a b| ≤ M_mat := fun a b => by
      have h1 : |L a b| ≤ ∑ c : Fin 3, |L a c| :=
        Finset.single_le_sum (f := fun c : Fin 3 => |L a c|)
          (fun _ _ => abs_nonneg _) (mem_univ b)
      have h2 : (∑ c : Fin 3, |L a c|) ≤ ∑ r : Fin 3, ∑ c : Fin 3, |L r c| :=
        Finset.single_le_sum (f := fun r : Fin 3 => ∑ c : Fin 3, |L r c|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
      have h3 : 0 ≤ ∑ r : Fin 3, ∑ c : Fin 3, |L⁻¹ r c| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp [M_mat]; linarith
    have hVL_i : ∀ i : Fin 3, |V_L x i| ≤ 3 * M_mat * C_K := fun i => by
      dsimp [V_L, Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have ht : ∀ m : Fin 3, |L⁻¹ i m * V_unit q m| ≤ M_mat * C_K := fun m => by
        rw [abs_mul]
        exact mul_le_mul (hLinv_entry i m) (hV_comp_le m) (abs_nonneg _)
          (by nlinarith [hM_mat_ge, hC_K_ge])
      have hsum := Finset.sum_le_sum (s := univ) fun m _ => ht m
      dsimp [q] at hsum
      simp only [Fin.sum_univ_three] at hsum ⊢
      linarith
    have hVL_sq : euclidSqFin 3 (V_L x) ≤ C₁ ^ 2 := by
      have hi_sq : ∀ i : Fin 3, (V_L x i) ^ 2 ≤ (3 * M_mat * C_K) ^ 2 := fun i =>
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (by nlinarith [hM_mat_ge, hC_K_ge] : 0 ≤ 3 * M_mat * C_K)]
          exact hVL_i i)
      unfold euclidSqFin
      have hsum := Finset.sum_le_sum (s := univ) fun i _ => hi_sq i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum
      dsimp [C₁]
      have : 1 ≤ M_mat ^ 2 := by nlinarith [hM_mat_ge]
      nlinarith [hsum, hM_mat_ge, hC_K_ge]
    have hVL_pd : ∀ i j : Fin 3, |pderiv3 j (fun y => V_L y i) x| ≤ C₁ := by
      intro i j
      have hφ_fderiv : HasFDerivAt φ_L
          (ContinuousLinearMap.pi fun r : Fin 3 =>
            ∑ c : Fin 3, L r c • coordCLM3 c) x := by
        rw [hasFDerivAt_pi]
        intro r
        have hfn : (fun y : Vec3 => φ_L y r) =
            fun y : Vec3 => q₀ r + ∑ c : Fin 3, L r c * y c := by
          ext y; dsimp [φ_L]; simp [Matrix.mulVec, dotProduct]
        rw [hfn]
        have hsum := HasFDerivAt.sum fun c (_ : c ∈ (univ : Finset (Fin 3))) =>
          ((coordCLM3 c).hasFDerivAt (x := x)).const_mul (L r c)
        simpa [_root_.sum_apply, _root_.smul_apply, smul_eq_mul] using
          hsum.const_add (q₀ r)
      have hp_comp : ∀ m : Fin 3,
          pderiv3 j (fun y => V_unit (φ_L y) m) x =
            ∑ r : Fin 3, L r j * pderiv3 r (fun z => V_unit z m) q := by
        intro m
        have hVm_diff : DifferentiableAt ℝ (fun z => V_unit z m) q :=
          ((((coordCLM3 m).contDiff.comp_contDiffOn hV_unit_cd).contDiffAt
            (hW_plus_open.mem_nhds hxW)).of_le (by simp)).differentiableAt one_ne_zero
        have hcomp := hVm_diff.hasFDerivAt.comp x hφ_fderiv
        unfold pderiv3
        change fderiv ℝ ((fun z => V_unit z m) ∘ φ_L) x (basisVec3 j) = _
        rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
          fderiv_apply_eq_sum_pderiv3 (fun z => V_unit z m) q]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        fin_cases j <;> simp [coordCLM3, basisVec3, Fin.sum_univ_three]
      have hVL_sum_pd :
          pderiv3 j (fun y => V_L y i) x =
            ∑ m : Fin 3, L⁻¹ i m * pderiv3 j (fun y => V_unit (φ_L y) m) x := by
        have hfn : (fun y => V_L y i) = fun y => ∑ m : Fin 3, L⁻¹ i m * V_unit (φ_L y) m := by
          ext y; dsimp [V_L]; simp [Matrix.mulVec, dotProduct]
        rw [hfn]
        have hdiff_each : ∀ m ∈ (univ : Finset (Fin 3)),
            DifferentiableAt ℝ (fun y => L⁻¹ i m * V_unit (φ_L y) m) x := by
          intro m _
          have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L⁻¹ i m * V_unit (φ_L y) m) W_L :=
            contDiffOn_const.mul
              ((((coordCLM3 m).contDiff.comp_contDiffOn hV_unit_cd).comp
                hφ_cd.contDiffOn fun y hy => hy))
          exact ((hcd.contDiffAt (hW_L_open.mem_nhds hxW)).of_le (by simp)).differentiableAt
            one_ne_zero
        rw [pderiv3_sum univ hdiff_each]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hdiff_m : DifferentiableAt ℝ (fun y => V_unit (φ_L y) m) x := by
          have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => V_unit (φ_L y) m) W_L :=
            (((coordCLM3 m).contDiff.comp_contDiffOn hV_unit_cd).comp
              hφ_cd.contDiffOn fun y hy => hy)
          exact ((hcd.contDiffAt (hW_L_open.mem_nhds hxW)).of_le (by simp)).differentiableAt
            one_ne_zero
        rw [pderiv3_mul (differentiableAt_const _) hdiff_m, pderiv3_const]
        ring
      rw [hVL_sum_pd]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hm_le : ∀ m : Fin 3,
          |L⁻¹ i m * pderiv3 j (fun y => V_unit (φ_L y) m) x| ≤
            3 * M_mat ^ 2 * C_K := by
        intro m
        rw [hp_comp m, abs_mul]
        have hsum_r : |∑ r : Fin 3, L r j * pderiv3 r (fun z => V_unit z m) q| ≤
            3 * (M_mat * C_K) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hr : ∀ r : Fin 3,
              |L r j * pderiv3 r (fun z => V_unit z m) q| ≤ M_mat * C_K := fun r => by
            rw [abs_mul]
            exact mul_le_mul (hL_entry r j) (hV_pd_K m r) (abs_nonneg _) (by positivity)
          simpa [Fin.sum_univ_three] using Finset.sum_le_sum (s := univ) fun r _ => hr r
        calc |L⁻¹ i m| * |∑ r : Fin 3, L r j * pderiv3 r (fun z => V_unit z m) q|
            ≤ M_mat * (3 * (M_mat * C_K)) :=
              mul_le_mul (hLinv_entry i m) hsum_r (abs_nonneg _) (by positivity)
          _ = 3 * M_mat ^ 2 * C_K := by ring
      have hsum_m := Finset.sum_le_sum (s := univ) fun m _ => hm_le m
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum_m
      dsimp [C₁]; linarith
    have hρ_le : ∀ j : Fin 3, |pderiv3 j ρ q / ρ q| ≤ C₁ := fun j =>
      (hρ_pd_K j).trans (by
        dsimp [C₁]
        have : 1 ≤ M_mat ^ 2 := by nlinarith [hM_mat_ge]
        nlinarith [hC_K_ge])
    have hq_norm : quadForm3 (h_L x) (V_L x) = -1 := by
      have hLL : L.mulVec (V_L x) = V_unit q := by
        dsimp [V_L]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec]
      have hqf_pull : quadForm3 (h_L x) (V_L x) =
          quadForm3 (quotientMetric3 S q) (L.mulVec (V_L x)) := by
        dsimp [h_L]; unfold quadForm3 bilinForm3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        ring
      rw [hqf_pull, hLL]
      dsimp [V_unit]
      obtain ⟨hρ_pos, hZ₃_norm, _⟩ := hρ_props q hxW
      change 0 < ρ q at hρ_pos
      change quadForm3 (quotientMetric3 S q) (Z₃ q) = -(ρ q) ^ 2 at hZ₃_norm
      have hsc : quadForm3 (quotientMetric3 S q) ((ρ q)⁻¹ • Z₃ q) =
          ((ρ q)⁻¹) ^ 2 * quadForm3 (quotientMetric3 S q) (Z₃ q) := by
        unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsc, hZ₃_norm]
      field_simp [ne_of_gt hρ_pos]
    exact ⟨hVL_sq, hVL_pd, hρ_le, hq_norm⟩
  -- Complete unit flow `Ψ_V t x = L⁻¹ *ᵥ (Φ₃ (t / ρ (φ_L x)) (φ_L x) - q₀)` on `W_L`
  let Ψ_V : ℝ → Vec3 → Vec3 := fun t x =>
    L⁻¹.mulVec (Φ₃ (t / ρ (φ_L x)) (φ_L x) - q₀)
  have hΨ_V_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Ψ_V p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ W_L) := by
    have hρ_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => ρ (φ_L p.2))
        ((Set.univ : Set ℝ) ×ˢ W_L) :=
      hρ_cd.comp (hφ_cd.comp contDiff_snd).contDiffOn fun p hp => hp.2
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => (p.1 / ρ (φ_L p.2), φ_L p.2))
        ((Set.univ : Set ℝ) ×ˢ W_L) :=
      (contDiff_fst.contDiffOn.div hρ_comp fun p hp =>
        ne_of_gt (hρ_props (φ_L p.2) hp.2).1).prodMk
        ((hφ_cd.comp contDiff_snd).contDiffOn)
    have hΦ_comp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => Φ₃ (p.1 / ρ (φ_L p.2)) (φ_L p.2))
        ((Set.univ : Set ℝ) ×ˢ W_L) :=
      hΦ₃_smooth.comp harg fun p hp => ⟨trivial, hp.2⟩
    refine contDiffOn_pi.mpr fun i => ?_
    have : (fun p : ℝ × Vec3 => Ψ_V p.1 p.2 i) =
        fun p : ℝ × Vec3 =>
          ∑ j : Fin 3, L⁻¹ i j * (Φ₃ (p.1 / ρ (φ_L p.2)) (φ_L p.2) j - q₀ j) := by
      ext p; dsimp [Ψ_V]; simp [Matrix.mulVec, dotProduct]
    rw [this]
    exact ContDiffOn.sum fun j _ =>
      contDiffOn_const.mul ((((coordCLM3 j).contDiff).comp_contDiffOn hΦ_comp).sub contDiffOn_const)
  have hΨ_V_props : ∀ x ∈ W_L,
      Ψ_V 0 x = x ∧
      ∀ t : ℝ,
        φ_L (Ψ_V t x) = Φ₃ (t / ρ (φ_L x)) (φ_L x) ∧
        Ψ_V t x ∈ W_L ∧
        Ψ_V (-t) (Ψ_V t x) = x ∧
        (∀ i : Fin 3, HasDerivAt (fun s => Ψ_V s x i) (V_L (Ψ_V t x) i) t) := by
    intro x hxW
    let q : Vec3 := φ_L x
    have hρq_pos : 0 < ρ q := (hρ_props q hxW).1
    have hφ_Ψ : ∀ t : ℝ, φ_L (Ψ_V t x) = Φ₃ (t / ρ q) q := fun t => by
      dsimp [φ_L, Ψ_V]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec, add_sub_cancel]
    have h0 : Ψ_V 0 x = x := by
      dsimp [Ψ_V, Φ₃]
      have hx₀W : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hxW.1
      rw [zero_div, hpflow.flow_zero _ hx₀W]
      have hproj0 : spatialProj4 (spacetimePoint4 0 q) = q := rfl
      rw [hproj0]
      dsimp [q, φ_L]
      rw [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL, Matrix.one_mulVec]
    refine ⟨h0, fun t => ?_⟩
    obtain ⟨hqt_W, hρ_qt, hhd_qt⟩ := hΦ₃_in_Wplus_and_ρ q hxW (t / ρ q)
    have hΨt_W : Ψ_V t x ∈ W_L := by show φ_L (Ψ_V t x) ∈ W_plus; rwa [hφ_Ψ t]
    have hinv_t : Ψ_V (-t) (Ψ_V t x) = x := by
      dsimp [Ψ_V]
      rw [hφ_Ψ t, hρ_qt]
      dsimp [Φ₃]
      have hx₀W : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hxW.1
      let y : Vec4 := Φ (t / ρ q) (spacetimePoint4 0 q)
      have hyW : y ∈ stationaryCylinder4 (extDomain3 S P H) := hpflow.flow_maps _ _ hx₀W
      have hq_t_W : spacetimePoint4 0 (spatialProj4 y) ∈ stationaryCylinder4 (extDomain3 S P H) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 (spatialProj4 y)).mpr hyW
      have hy_eq : stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) = y := by
        ext μ; fin_cases μ
        · simp [stationaryFlow4, spacetimePoint4]
        · rfl
        · rfl
        · rfl
      have hstat := hpflow.flow_stationary (-t / ρ q) (y 0)
        (spacetimePoint4 0 (spatialProj4 y)) hq_t_W
      rw [hy_eq] at hstat
      have hback : Φ (-t / ρ q) y = spacetimePoint4 0 q := by
        dsimp [y]
        rw [← hpflow.flow_add (-t / ρ q) (t / ρ q) _ hx₀W,
          show -t / ρ q + t / ρ q = 0 by ring, hpflow.flow_zero _ hx₀W]
      rw [hback] at hstat
      have hproj_back : spatialProj4 (Φ (-t / ρ q) (spacetimePoint4 0 (spatialProj4 y))) = q := by
        have h1 := congr_arg spatialProj4 hstat
        have h2 : spatialProj4 (stationaryFlow4 (y 0) (Φ (-t / ρ q)
            (spacetimePoint4 0 (spatialProj4 y)))) =
            spatialProj4 (Φ (-t / ρ q) (spacetimePoint4 0 (spatialProj4 y))) := rfl
        have h3 : spatialProj4 (spacetimePoint4 0 q) = q := rfl
        rw [h3, h2] at h1; exact h1.symm
      rw [hproj_back]
      dsimp [q, φ_L]
      rw [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL, Matrix.one_mulVec]
    have hhd_Ψ : ∀ i : Fin 3, HasDerivAt (fun s => Ψ_V s x i) (V_L (Ψ_V t x) i) t := by
      intro i
      have hscale : HasDerivAt (fun s : ℝ => s / ρ q) ((ρ q)⁻¹) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((ρ q)⁻¹)
      have hcomp_j : ∀ j : Fin 3,
          HasDerivAt (fun s : ℝ => Φ₃ (s / ρ q) q j - q₀ j)
            ((ρ q)⁻¹ * Z₃ (Φ₃ (t / ρ q) q) j) t := fun j => by
        have h1 := ((hhd_qt j).comp t hscale).sub_const (q₀ j)
        exact h1.congr_deriv (by ring)
      have hfn : (fun s => Ψ_V s x i) =
          fun s => ∑ j : Fin 3, L⁻¹ i j * (Φ₃ (s / ρ q) q j - q₀ j) := by
        ext s; dsimp [Ψ_V, q]; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) =>
        (hcomp_j j).const_mul (L⁻¹ i j)
      refine hsum.congr_deriv ?_
      dsimp [V_L, V_unit]
      rw [hφ_Ψ t, hρ_qt]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact ⟨hφ_Ψ t, hΨt_W, hinv_t, hhd_Ψ⟩
  -- Variational derivative `(d/dt) (fderiv ℝ (Ψ_V t) x u) = fderiv ℝ V_L (Ψ_V t x) (fderiv ℝ (Ψ_V t) x u)`
  have hΨ_fderiv_hd : ∀ x ∈ W_L, ∀ u : Vec3, ∀ t : ℝ, ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ => fderiv ℝ (Ψ_V s) x u i)
        (∑ j : Fin 3, fderiv ℝ (Ψ_V t) x u j * pderiv3 j (fun y => V_L y i) (Ψ_V t x)) t := by
    intro x₀ hx₀ u t₀ i
    let G : ℝ × Vec3 → ℝ := fun p => Ψ_V p.1 p.2 i
    have hDom_open : IsOpen ((Set.univ : Set ℝ) ×ˢ W_L) := isOpen_univ.prod hW_L_open
    have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G ((Set.univ : Set ℝ) ×ˢ W_L) :=
      ((coordCLM3 i).contDiff).comp_contDiffOn hΨ_V_smooth
    have hdfG_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ G) ((Set.univ : Set ℝ) ×ˢ W_L) :=
      hG_cd.fderiv_of_isOpen hDom_open (by simp)
    have hdfG_diff : DifferentiableAt ℝ (fderiv ℝ G) (t₀, x₀) :=
      ((hdfG_cd.contDiffAt (hDom_open.mem_nhds ⟨trivial, hx₀⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΨ_diff : ∀ s : ℝ, ∀ y ∈ W_L, DifferentiableAt ℝ (Ψ_V s) y := by
      intro s y hy
      have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Ψ_V p.1 p.2) (s, y) :=
        hΨ_V_smooth.contDiffAt (hDom_open.mem_nhds ⟨trivial, hy⟩)
      exact ((hp.comp y (contDiffAt_const.prodMk contDiffAt_id)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hsymm : fderiv ℝ (fderiv ℝ G) (t₀, x₀) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), u) =
        fderiv ℝ (fderiv ℝ G) (t₀, x₀) ((0 : ℝ), u) ((1 : ℝ), (0 : Vec3)) := by
      refine second_derivative_symmetric_of_eventually (f := G) ?_ hdfG_diff.hasFDerivAt _ _
      filter_upwards [hDom_open.mem_nhds ⟨trivial, hx₀⟩] with p hp
      exact (((hG_cd.contDiffAt (hDom_open.mem_nhds hp)).of_le
        (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    have hlhs : HasDerivAt (fun s : ℝ => fderiv ℝ G (s, x₀) ((0 : ℝ), u))
        (fderiv ℝ (fderiv ℝ G) (t₀, x₀) ((1 : ℝ), (0 : Vec3)) ((0 : ℝ), u)) t₀ := by
      have hin : HasDerivAt (fun s : ℝ => (s, x₀)) ((1 : ℝ), (0 : Vec3)) t₀ :=
        (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
      have hcomp1 := HasFDerivAt.comp_hasDerivAt t₀ (l := fderiv ℝ G)
        (f := fun s : ℝ => (s, x₀)) hdfG_diff.hasFDerivAt hin
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), u)).hasFDerivAt.comp_hasDerivAt t₀ hcomp1
    have hlhs_eq : (fun s : ℝ => fderiv ℝ (Ψ_V s) x₀ u i) =ᶠ[𝓝 t₀]
        fun s : ℝ => fderiv ℝ G (s, x₀) ((0 : ℝ), u) := by
      refine Filter.Eventually.of_forall fun s => ?_
      have hG_at : DifferentiableAt ℝ G (s, x₀) :=
        ((hG_cd.contDiffAt (hDom_open.mem_nhds ⟨trivial, hx₀⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin_y : HasFDerivAt (fun z : Vec3 => (s, z))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) x₀ :=
        (hasFDerivAt_const s x₀).prodMk (hasFDerivAt_id x₀)
      have hc1 : HasFDerivAt (fun z : Vec3 => Ψ_V s z i)
          ((fderiv ℝ G (s, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x₀ :=
        hG_at.hasFDerivAt.comp x₀ hin_y
      have hc2 : HasFDerivAt (fun z : Vec3 => Ψ_V s z i)
          ((coordCLM3 i).comp (fderiv ℝ (Ψ_V s) x₀)) x₀ :=
        (coordCLM3 i).hasFDerivAt.comp x₀ (hΨ_diff s x₀ hx₀).hasFDerivAt
      simpa using congr_arg (fun T : Vec3 →L[ℝ] ℝ => T u) (hc2.unique hc1)
    have hrhs : fderiv ℝ (fderiv ℝ G) (t₀, x₀) ((0 : ℝ), u) ((1 : ℝ), (0 : Vec3)) =
        ∑ j : Fin 3, fderiv ℝ (Ψ_V t₀) x₀ u j * pderiv3 j (fun y => V_L y i) (Ψ_V t₀ x₀) := by
      have hin_z : HasFDerivAt (fun z : Vec3 => (t₀, z))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) x₀ :=
        (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
      have hc1 : HasFDerivAt (fun z : Vec3 => fderiv ℝ G (t₀, z) ((1 : ℝ), (0 : Vec3)))
          (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).comp
            (fderiv ℝ (fderiv ℝ G) (t₀, x₀))).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x₀ :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).hasFDerivAt.comp (t₀, x₀)
          hdfG_diff.hasFDerivAt).comp x₀ hin_z
      have hev_V : (fun z : Vec3 => fderiv ℝ G (t₀, z) ((1 : ℝ), (0 : Vec3))) =ᶠ[𝓝 x₀]
          fun z : Vec3 => V_L (Ψ_V t₀ z) i := by
        filter_upwards [hW_L_open.mem_nhds hx₀] with z hz
        have hG_z : DifferentiableAt ℝ G (t₀, z) :=
          ((hG_cd.contDiffAt (hDom_open.mem_nhds ⟨trivial, hz⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd_z : HasDerivAt (fun s : ℝ => Ψ_V s z i)
            (fderiv ℝ G (t₀, z) ((1 : ℝ), (0 : Vec3))) t₀ :=
          HasFDerivAt.comp_hasDerivAt t₀ (l := G) (f := fun s : ℝ => (s, z))
            hG_z.hasFDerivAt ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ z))
        exact hd_z.unique (((hΨ_V_props z hz).2 t₀).2.2.2 i)
      have hVLi_diff : DifferentiableAt ℝ (fun y => V_L y i) (Ψ_V t₀ x₀) :=
        ((((coordCLM3 i).contDiff.comp_contDiffOn hVL_cd).contDiffAt
          (hW_L_open.mem_nhds ((hΨ_V_props x₀ hx₀).2 t₀).2.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hc2 : HasFDerivAt (fun z : Vec3 => V_L (Ψ_V t₀ z) i)
          ((fderiv ℝ (fun y => V_L y i) (Ψ_V t₀ x₀)).comp (fderiv ℝ (Ψ_V t₀) x₀)) x₀ :=
        hVLi_diff.hasFDerivAt.comp x₀ (hΨ_diff t₀ x₀ hx₀).hasFDerivAt
      have heq_clm := (hc1.congr_of_eventuallyEq hev_V.symm).unique hc2
      have hval := congr_arg (fun T : Vec3 →L[ℝ] ℝ => T u) heq_clm
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.apply_apply] at hval
      rw [hval, fderiv_apply_eq_sum_pderiv3 (fun y => V_L y i) (Ψ_V t₀ x₀) (fderiv ℝ (Ψ_V t₀) x₀ u)]
    rw [hsymm, hrhs] at hlhs
    exact hlhs.congr_of_eventuallyEq hlhs_eq
  -- Gronwall Jacobian bound & second-derivative bound on `U_L \ H_L`
  have hΨ_gron_and_taylor : ∀ x ∈ U_L \ H_L, ∀ t : ℝ,
      (∀ u : Vec3,
        euclidNorm3 (fderiv ℝ (Ψ_V t) x u) ≤ Real.exp (3 * C₁ * |t|) * euclidNorm3 u) ∧
      (∀ i : Fin 3, |Ψ_V t x i - (x i + t * V_L x i)| ≤ (3 * C₁ ^ 2) * t ^ 2) ∧
      euclidNorm3 (Ψ_V t x - x) ≤ 2 * C₁ * |t| := by
    intro x hx t
    have hxW : x ∈ W_L := hUL_sdiff_sub_WL hx
    have hq_sdiff : φ_L x ∈ U_amb \ H := ⟨hx.1, hx.2⟩
    have horb_s : ∀ s : ℝ, ∀ α : ℝ, Φ₃ α (φ_L (Ψ_V s x)) ∈ K_orb := by
      intro s α
      rw [((hΨ_V_props x hxW).2 s).1]
      exact (horb_K (φ_L x) hq_sdiff (s / ρ (φ_L x))).2 α
    have hVL_along : ∀ s : ℝ,
        euclidSqFin 3 (V_L (Ψ_V s x)) ≤ C₁ ^ 2 ∧
        (∀ i j : Fin 3, |pderiv3 j (fun y => V_L y i) (Ψ_V s x)| ≤ C₁) := by
      intro s
      have h := hVL_est_of_orb (Ψ_V s x) ((hΨ_V_props x hxW).2 s).2.1 (horb_s s)
      exact ⟨h.1, h.2.1⟩
    refine ⟨fun u => ?_, fun i => ?_, ?_⟩
    · let f : ℝ → ℝ := fun s => euclidSqFin 3 (fderiv ℝ (Ψ_V s) x u)
      let f' : ℝ → ℝ := fun s =>
        ∑ i : Fin 3, 2 * fderiv ℝ (Ψ_V s) x u i *
          (∑ j : Fin 3, fderiv ℝ (Ψ_V s) x u j * pderiv3 j (fun y => V_L y i) (Ψ_V s x))
      have hf_nn : ∀ s ∈ uIcc 0 t, 0 ≤ f s := fun _ _ => euclidSqFin_nonneg 3 _
      have hf_hd : ∀ s ∈ uIcc 0 t, HasDerivAt f (f' s) s := by
        intro s _
        dsimp [f, f']; unfold euclidSqFin
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hi := hΨ_fderiv_hd x hxW u s i
        simpa only [← sq] using (hi.fun_mul hi).congr_deriv (by ring)
      have hf_bd : ∀ s ∈ uIcc 0 t, |f' s| ≤ (6 * C₁) * f s := by
        intro s _
        dsimp [f', f]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        let w : Vec3 := fderiv ℝ (Ψ_V s) x u
        have hpd := (hVL_along s).2
        have hi_bd : ∀ i : Fin 3,
            |2 * w i * (∑ j : Fin 3, w j * pderiv3 j (fun y => V_L y i) (Ψ_V s x))| ≤
              2 * C₁ * |w i| * (∑ j : Fin 3, |w j|) := by
          intro i
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          have hsum_j : |∑ j : Fin 3, w j * pderiv3 j (fun y => V_L y i) (Ψ_V s x)| ≤
              C₁ * ∑ j : Fin 3, |w j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, mul_comm |w j|]
            exact mul_le_mul_of_nonneg_right (hpd i j) (abs_nonneg _)
          calc 2 * |w i| * |∑ j : Fin 3, w j * pderiv3 j (fun y => V_L y i) (Ψ_V s x)|
              ≤ 2 * |w i| * (C₁ * ∑ j : Fin 3, |w j|) :=
                mul_le_mul_of_nonneg_left hsum_j (by positivity)
            _ = 2 * C₁ * |w i| * (∑ j : Fin 3, |w j|) := by ring
        have hsum_i := Finset.sum_le_sum (s := univ) fun i _ => hi_bd i
        have hsq_3 : (∑ i : Fin 3, |w i|) ^ 2 ≤ 3 * euclidSqFin 3 w := by
          unfold euclidSqFin
          simp only [Fin.sum_univ_three]
          have h0 : |w 0| ^ 2 = (w 0) ^ 2 := sq_abs _
          have h1 : |w 1| ^ 2 = (w 1) ^ 2 := sq_abs _
          have h2 : |w 2| ^ 2 = (w 2) ^ 2 := sq_abs _
          nlinarith [sq_nonneg (|w 0| - |w 1|), sq_nonneg (|w 1| - |w 2|),
            sq_nonneg (|w 2| - |w 0|)]
        have hrew : (∑ i : Fin 3, 2 * C₁ * |w i| * (∑ j : Fin 3, |w j|)) =
            2 * C₁ * (∑ i : Fin 3, |w i|) ^ 2 := by
          simp only [Fin.sum_univ_three]; ring
        rw [hrew] at hsum_i
        exact hsum_i.trans (by nlinarith [hC₁_ge, hsq_3])
      have hgr := gronwall_le_exp_of_hasDerivAt_uIcc hf_nn hf_hd hf_bd
      have hf0 : f 0 = euclidSqFin 3 u := by
        dsimp [f]
        have hev0 : Ψ_V 0 =ᶠ[𝓝 x] fun y : Vec3 => y := by
          filter_upwards [hW_L_open.mem_nhds hxW] with z hz
          exact (hΨ_V_props z hz).1
        rw [Filter.EventuallyEq.fderiv_eq hev0, fderiv_fun_id, ContinuousLinearMap.id_apply]
      rw [hf0, sub_zero] at hgr
      have hsqrt := Real.sqrt_le_sqrt hgr
      rw [← euclidNorm3_eq_sqrt, Real.sqrt_mul (Real.exp_nonneg _), ← euclidNorm3_eq_sqrt] at hsqrt
      have hexp_half : Real.sqrt (Real.exp (6 * C₁ * |t|)) = Real.exp (3 * C₁ * |t|) := by
        rw [show 6 * C₁ * |t| = (3 * C₁ * |t|) + (3 * C₁ * |t|) by ring,
          Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_nonneg _)]
      rwa [hexp_half] at hsqrt
    · -- Second-order Taylor bound `|Ψ_V t x i - (x i + t * V_L x i)| ≤ (3 * C₁ ^ 2) * t ^ 2`
      let acc_i : ℝ → ℝ := fun s =>
        ∑ j : Fin 3, V_L (Ψ_V s x) j * pderiv3 j (fun y => V_L y i) (Ψ_V s x)
      have h1_hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => Ψ_V r x i) (V_L (Ψ_V s x) i) s :=
        fun s _ => ((hΨ_V_props x hxW).2 s).2.2.2 i
      have h2_hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => V_L (Ψ_V r x) i) (acc_i s) s := by
        intro s _
        have hVLi_diff : DifferentiableAt ℝ (fun y => V_L y i) (Ψ_V s x) :=
          ((((coordCLM3 i).contDiff.comp_contDiffOn hVL_cd).contDiffAt
            (hW_L_open.mem_nhds ((hΨ_V_props x hxW).2 s).2.1)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd := hasDerivAt_comp_vec3 hVLi_diff ((hΨ_V_props x hxW).2 s).2.2.2
        refine hd.congr_deriv ?_
        dsimp [acc_i]; unfold dirDeriv3; simp only [Fin.sum_univ_three]
      have hacc_bd : ∀ s ∈ uIcc 0 t, |acc_i s| ≤ 3 * C₁ ^ 2 := by
        intro s _
        dsimp [acc_i]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        obtain ⟨hv_sq, hpd⟩ := hVL_along s
        have hv_norm : euclidNorm3 (V_L (Ψ_V s x)) ≤ C₁ := by
          rw [euclidNorm3_eq_sqrt]
          exact (Real.sqrt_le_sqrt hv_sq).trans_eq (Real.sqrt_sq (by linarith [hC₁_ge]))
        have hj : ∀ j : Fin 3,
            |V_L (Ψ_V s x) j * pderiv3 j (fun y => V_L y i) (Ψ_V s x)| ≤ C₁ ^ 2 := fun j => by
          rw [abs_mul]
          have hvj : |V_L (Ψ_V s x) j| ≤ C₁ := by
            have h1 := (norm_le_pi_norm (V_L (Ψ_V s x)) j).trans (norm_pi_le_euclidNorm3 _)
            rw [Real.norm_eq_abs] at h1
            exact h1.trans hv_norm
          calc |V_L (Ψ_V s x) j| * |pderiv3 j (fun y => V_L y i) (Ψ_V s x)|
              ≤ C₁ * C₁ := mul_le_mul hvj (hpd i j) (abs_nonneg _) (by linarith [hC₁_ge])
            _ = C₁ ^ 2 := by ring
        have hsum := Finset.sum_le_sum (s := univ) fun j _ => hj j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hsum
        linarith
      have htay := taylor2_rem_le_of_hasDerivAt_uIcc (M := 3 * C₁ ^ 2) (by positivity)
        h1_hd h2_hd hacc_bd
      rwa [(hΨ_V_props x hxW).1, sub_zero] at htay
    · -- First-order displacement bound `euclidNorm3 (Ψ_V t x - x) ≤ 2 * C₁ * |t|`
      have hcoord : ∀ i : Fin 3, |(Ψ_V t x - x) i| ≤ C₁ * |t| := by
        intro i
        have h1_hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => Ψ_V r x i) (V_L (Ψ_V s x) i) s :=
          fun s _ => ((hΨ_V_props x hxW).2 s).2.2.2 i
        have hv_bd : ∀ s ∈ uIcc 0 t, |V_L (Ψ_V s x) i| ≤ C₁ := by
          intro s _
          have hv_sq := (hVL_along s).1
          have hv_norm : euclidNorm3 (V_L (Ψ_V s x)) ≤ C₁ := by
            rw [euclidNorm3_eq_sqrt]
            exact (Real.sqrt_le_sqrt hv_sq).trans_eq (Real.sqrt_sq (by linarith [hC₁_ge]))
          have h1 := (norm_le_pi_norm (V_L (Ψ_V s x)) i).trans (norm_pi_le_euclidNorm3 _)
          rw [Real.norm_eq_abs] at h1
          exact h1.trans hv_norm
        have hmvt := abs_sub_le_of_hasDerivAt_uIcc h1_hd hv_bd
        rwa [(hΨ_V_props x hxW).1, sub_zero] at hmvt
      refine (euclidNorm3_le_two_mul_norm_pi _).trans ?_
      have hpi : ‖Ψ_V t x - x‖ ≤ C₁ * |t| :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
          simpa [Real.norm_eq_abs] using hcoord i
      linarith
  -- Assemble all conclusions of `maximal_ext_unit_flow_and_ball_limits`
  refine ⟨U_amb, r_amb, C₁, hU_amb_open, hq₀_Uamb, hU_amb_erg, hU_amb_sdiff,
    hr_amb_pos, hC₁_ge, h4r_sub_UL, ?_, ?_⟩
  · intro x hx
    exact hVL_est_of_orb x (hUL_sdiff_sub_WL hx) fun θ =>
      (horb_K (φ_L x) ⟨hx.1, hx.2⟩ θ).1.1
  · intro r₀ hr₀_pos hr₀_le c R hR_pos hball_sub
    have hball_in_UL_sdiff : euclidBall3 c R ⊆ U_L \ H_L := by
      intro x hx
      obtain ⟨hx_2r, hx_notH⟩ := hball_sub hx
      refine ⟨h4r_sub_UL ((mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_), hx_notH⟩
      have h1 := (mem_euclidBall3_iff_norm (by positivity)).mp hx_2r
      linarith
    have hball_conv : Convex ℝ (euclidBall3 c R) := by
      intro x hx y hy a b ha hb hab
      rw [mem_euclidBall3_iff_norm hR_pos] at hx hy ⊢
      have hrew : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
        calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
          _ = a • (x - c) + b • (y - c) := by rw [add_smul]; ext i; simp; ring
      rw [hrew]
      calc euclidNorm3 (a • (x - c) + b • (y - c))
          ≤ euclidNorm3 (a • (x - c)) + euclidNorm3 (b • (y - c)) := euclidNorm3_add_le _ _
        _ = a * euclidNorm3 (x - c) + b * euclidNorm3 (y - c) := by
            rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * R + b * R := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · simp at hab; subst hab; simp [hy]
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
                (mul_le_mul_of_nonneg_left hy.le hb)
        _ = R := by rw [← add_mul, hab, one_mul]
    -- Lipschitz estimate for `V_L` on `euclidBall3 c R`
    have hVL_lip_ball : ∀ x ∈ euclidBall3 c R, ∀ y ∈ euclidBall3 c R,
        euclidNorm3 (V_L y - V_L x) ≤ 6 * C₁ * euclidNorm3 (y - x) := by
      intro x hx y hy
      have hcoord : ∀ i : Fin 3, |(V_L y - V_L x) i| ≤ 3 * C₁ * euclidNorm3 (y - x) := by
        intro i
        have hdiff_on : ∀ z ∈ euclidBall3 c R, DifferentiableAt ℝ (fun w => V_L w i) z :=
          fun z hz =>
            ((((coordCLM3 i).contDiff.comp_contDiffOn hVL_cd).contDiffAt
              (hW_L_open.mem_nhds (hUL_sdiff_sub_WL (hball_in_UL_sdiff hz)))).of_le
              (by simp)).differentiableAt one_ne_zero
        let seg : ℝ → Vec3 := fun u => x + u • (y - x)
        have hseg_mem : ∀ u ∈ Icc (0 : ℝ) 1, seg u ∈ euclidBall3 c R := by
          intro u hu
          have hrew : seg u = (1 - u) • x + u • y := by
            dsimp [seg]; ext k; simp; ring
          rw [hrew]
          exact hball_conv hx hy (by linarith [hu.2]) hu.1 (by ring)
        have hseg_hd : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun r => V_L (seg r) i)
              (∑ j : Fin 3, (y - x) j * pderiv3 j (fun w => V_L w i) (seg u)) u := by
          intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          have hcurve : ∀ j : Fin 3, HasDerivAt (fun r => seg r j) ((y - x) j) u := fun j => by
            dsimp [seg]
            simpa using ((hasDerivAt_id u).mul_const ((y - x) j)).const_add (x j)
          have hd := hasDerivAt_comp_vec3 (hdiff_on (seg u) (hseg_mem u hu)) hcurve
          exact hd.congr_deriv (by unfold dirDeriv3; rfl)
        have hseg_bd : ∀ u ∈ uIcc (0 : ℝ) 1,
            |∑ j : Fin 3, (y - x) j * pderiv3 j (fun w => V_L w i) (seg u)| ≤
              3 * C₁ * euclidNorm3 (y - x) := by
          intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          have hz_sdiff := hball_in_UL_sdiff (hseg_mem u hu)
          have hpd := (hVL_est_of_orb (seg u) (hUL_sdiff_sub_WL hz_sdiff) fun θ =>
            (horb_K (φ_L (seg u)) ⟨hz_sdiff.1, hz_sdiff.2⟩ θ).1.1).2.1
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hj : ∀ j : Fin 3,
              |(y - x) j * pderiv3 j (fun w => V_L w i) (seg u)| ≤
                C₁ * euclidNorm3 (y - x) := fun j => by
            rw [abs_mul, mul_comm |(y - x) j|]
            have h1 := (norm_le_pi_norm (y - x) j).trans (norm_pi_le_euclidNorm3 _)
            rw [Real.norm_eq_abs] at h1
            exact mul_le_mul (hpd i j) h1 (abs_nonneg _) (by linarith [hC₁_ge])
          have hsum := Finset.sum_le_sum (s := univ) fun j _ => hj j
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at hsum
          linarith
        have hmvt := abs_sub_le_of_hasDerivAt_uIcc hseg_hd hseg_bd
        have hs0 : seg 0 = x := by dsimp [seg]; simp
        have hs1 : seg 1 = y := by dsimp [seg]; simp
        rw [hs0, hs1, sub_zero, abs_of_pos zero_lt_one, mul_one] at hmvt
        simpa using hmvt
      refine (euclidNorm3_le_two_mul_norm_pi _).trans ?_
      have hpi : ‖V_L y - V_L x‖ ≤ 3 * C₁ * euclidNorm3 (y - x) :=
        (pi_norm_le_iff_of_nonneg
          (mul_nonneg (by linarith [hC₁_ge]) (euclidNorm3_nonneg _))).mpr fun i => by
          simpa [Real.norm_eq_abs] using hcoord i
      linarith
    -- Lipschitz estimate for `Ψ_V t` on `euclidBall3 c R`
    have hΨ_lip_ball : ∀ t : ℝ, ∀ x ∈ euclidBall3 c R, ∀ y ∈ euclidBall3 c R,
        euclidNorm3 (Ψ_V t y - Ψ_V t x) ≤
          2 * Real.exp (3 * C₁ * |t|) * euclidNorm3 (y - x) := by
      intro t x hx y hy
      let seg : ℝ → Vec3 := fun u => x + u • (y - x)
      have hseg_mem : ∀ u ∈ Icc (0 : ℝ) 1, seg u ∈ euclidBall3 c R := by
        intro u hu
        have hrew : seg u = (1 - u) • x + u • y := by
          dsimp [seg]; ext k; simp; ring
        rw [hrew]
        exact hball_conv hx hy (by linarith [hu.2]) hu.1 (by ring)
      have hΨt_diff : ∀ z ∈ W_L, DifferentiableAt ℝ (Ψ_V t) z := fun z hz => by
        have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Ψ_V p.1 p.2) (t, z) :=
          hΨ_V_smooth.contDiffAt ((isOpen_univ.prod hW_L_open).mem_nhds ⟨trivial, hz⟩)
        exact ((hp.comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcoord : ∀ i : Fin 3,
          |(Ψ_V t y - Ψ_V t x) i| ≤ Real.exp (3 * C₁ * |t|) * euclidNorm3 (y - x) := by
        intro i
        have hseg_hd : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun r => Ψ_V t (seg r) i) (fderiv ℝ (Ψ_V t) (seg u) (y - x) i) u := by
          intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          have hzW : seg u ∈ W_L := hUL_sdiff_sub_WL (hball_in_UL_sdiff (hseg_mem u hu))
          have hcurve : ∀ j : Fin 3, HasDerivAt (fun r => seg r j) ((y - x) j) u := fun j => by
            dsimp [seg]
            simpa using ((hasDerivAt_id u).mul_const ((y - x) j)).const_add (x j)
          have hΨti_diff : DifferentiableAt ℝ (fun z => Ψ_V t z i) (seg u) :=
            ((coordCLM3 i).differentiableAt.comp (seg u) (hΨt_diff (seg u) hzW))
          have hd := hasDerivAt_comp_vec3 hΨti_diff hcurve
          refine hd.congr_deriv ?_
          have h1 : dirDeriv3 (fun z => Ψ_V t z i) (seg u) (y - x) =
              fderiv ℝ (fun z => Ψ_V t z i) (seg u) (y - x) := by
            rw [fderiv_apply_eq_sum_pderiv3]; rfl
          rw [h1]
          have h2 := ((coordCLM3 i).hasFDerivAt.comp (seg u) (hΨt_diff (seg u) hzW).hasFDerivAt).fderiv
          exact congr_arg (fun T : Vec3 →L[ℝ] ℝ => T (y - x)) h2
        have hseg_bd : ∀ u ∈ uIcc (0 : ℝ) 1,
            |fderiv ℝ (Ψ_V t) (seg u) (y - x) i| ≤
              Real.exp (3 * C₁ * |t|) * euclidNorm3 (y - x) := by
          intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          have h1 := (norm_le_pi_norm (fderiv ℝ (Ψ_V t) (seg u) (y - x)) i).trans
            (norm_pi_le_euclidNorm3 _)
          rw [Real.norm_eq_abs] at h1
          exact h1.trans ((hΨ_gron_and_taylor (seg u)
            (hball_in_UL_sdiff (hseg_mem u hu)) t).1 (y - x))
        have hmvt := abs_sub_le_of_hasDerivAt_uIcc hseg_hd hseg_bd
        have hs0 : seg 0 = x := by dsimp [seg]; simp
        have hs1 : seg 1 = y := by dsimp [seg]; simp
        rw [hs0, hs1, sub_zero, abs_of_pos zero_lt_one, mul_one] at hmvt
        simpa using hmvt
      refine (euclidNorm3_le_two_mul_norm_pi _).trans ?_
      have hpi : ‖Ψ_V t y - Ψ_V t x‖ ≤ Real.exp (3 * C₁ * |t|) * euclidNorm3 (y - x) :=
        (pi_norm_le_iff_of_nonneg
          (mul_nonneg (Real.exp_nonneg _) (euclidNorm3_nonneg _))).mpr fun i => by
          simpa [Real.norm_eq_abs] using hcoord i
      linarith
    refine ⟨hVL_lip_ball, fun p hp_HL hp_dist => ?_⟩
    -- Canonical radial sequence `x_seq k = p + (1 / (k + 2)) • (c - p) ∈ euclidBall3 c R` converging to `p`
    let x_seq : ℕ → Vec3 := fun k => p + (1 / ((k : ℝ) + 2)) • (c - p)
    have hx_in_ball : ∀ k : ℕ, x_seq k ∈ euclidBall3 c R := by
      intro k
      rw [mem_euclidBall3_iff_norm hR_pos]
      have hrew : x_seq k - c = (1 - 1 / ((k : ℝ) + 2)) • (p - c) := by
        dsimp [x_seq]; ext i; simp; ring
      have hcoeff_pos : 0 < 1 - 1 / ((k : ℝ) + 2) := by
        have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr hk
        linarith
      have hcoeff_lt1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      rw [hrew, euclidNorm3_smul, abs_of_pos hcoeff_pos, hp_dist]
      nlinarith
    have hx_tend : Tendsto x_seq atTop (𝓝 p) := by
      have hinv0 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      have hsmul0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 2)) • (c - p)) atTop (𝓝 (0 : Vec3)) := by
        simpa only [one_div, zero_smul] using hinv0.smul_const (c - p)
      have hadd := (tendsto_const_nhds (x := p)).add hsmul0
      simpa only [add_zero] using hadd
    -- Cauchy convergence in `ℝ³` for `V_L (x_seq k)` and `Ψ_V t (x_seq k)`
    have hV_cauchy : CauchySeq (fun k => V_L (x_seq k)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have h_tend := Metric.tendsto_atTop.mp hx_tend (ε / (36 * C₁)) (by positivity)
      obtain ⟨N, hN⟩ := h_tend
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (norm_pi_le_euclidNorm3 _)
        (lt_of_le_of_lt (hVL_lip_ball (x_seq n) (hx_in_ball n) (x_seq m) (hx_in_ball m)) ?_)
      have hmn : dist (x_seq m) (x_seq n) < 2 * (ε / (36 * C₁)) :=
        (dist_triangle_right _ _ p).trans_lt (by linarith [hN m hm, hN n hn])
      rw [dist_eq_norm] at hmn
      have heucl : euclidNorm3 (x_seq m - x_seq n) ≤ 2 * ‖x_seq m - x_seq n‖ :=
        euclidNorm3_le_two_mul_norm_pi _
      have hC_pos : 0 < C₁ := by linarith [hC₁_ge]
      have : 6 * C₁ * (4 * (ε / (36 * C₁))) = (2 / 3 : ℝ) * ε := by
        field_simp [ne_of_gt hC_pos]; ring
      nlinarith
    obtain ⟨V_p, hVp_lim⟩ := cauchySeq_tendsto_of_complete hV_cauchy
    have hΨ_cauchy : ∀ t : ℝ, CauchySeq (fun k => Ψ_V t (x_seq k)) := by
      intro t
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let L_t : ℝ := 2 * Real.exp (3 * C₁ * |t|)
      have hLt_pos : 0 < L_t := by dsimp [L_t]; positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_tend (ε / (4 * L_t)) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (norm_pi_le_euclidNorm3 _)
        (lt_of_le_of_lt (hΨ_lip_ball t (x_seq n) (hx_in_ball n) (x_seq m) (hx_in_ball m)) ?_)
      have hmn : dist (x_seq m) (x_seq n) < 2 * (ε / (4 * L_t)) :=
        (dist_triangle_right _ _ p).trans_lt (by linarith [hN m hm, hN n hn])
      rw [dist_eq_norm] at hmn
      have heucl := euclidNorm3_le_two_mul_norm_pi (x_seq m - x_seq n)
      have hmul : L_t * (4 * (ε / (4 * L_t))) = ε := by
        field_simp [ne_of_gt hLt_pos]
      change L_t * euclidNorm3 (x_seq m - x_seq n) < ε
      have h1 : euclidNorm3 (x_seq m - x_seq n) < 4 * (ε / (4 * L_t)) := by linarith
      nlinarith
    choose p_flow hp_flow_lim using fun t => cauchySeq_tendsto_of_complete (hΨ_cauchy t)
    -- Independence of sequence `z_seq ∈ euclidBall3 c R` with `z_seq → p`
    have hV_any_seq : ∀ z_seq : ℕ → Vec3,
        (∀ k : ℕ, z_seq k ∈ euclidBall3 c R) →
        Tendsto z_seq atTop (𝓝 p) →
        Tendsto (fun k => V_L (z_seq k)) atTop (𝓝 V_p) := by
      intro z_seq hz_in hz_tend
      have hdiff0 : Tendsto (fun k => V_L (z_seq k) - V_L (x_seq k)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hzx : Tendsto (fun k => z_seq k - x_seq k) atTop (𝓝 0) := by
          simpa using hz_tend.sub hx_tend
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzx (ε / (18 * C₁)) (by positivity)
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_zero_right]
        refine lt_of_le_of_lt (norm_pi_le_euclidNorm3 _)
          (lt_of_le_of_lt (hVL_lip_ball (x_seq k) (hx_in_ball k) (z_seq k) (hz_in k)) ?_)
        have hk_lt := hN k hk
        rw [dist_zero_right] at hk_lt
        have heucl := euclidNorm3_le_two_mul_norm_pi (z_seq k - x_seq k)
        have hC_pos : 0 < C₁ := by linarith [hC₁_ge]
        have : 6 * C₁ * (2 * (ε / (18 * C₁))) = (2 / 3 : ℝ) * ε := by
          field_simp [ne_of_gt hC_pos]; ring
        nlinarith
      simpa using hdiff0.add hVp_lim
    -- Norm and `h_L`-unit-timelike property of `V_p`
    have hVp_sq : euclidSqFin 3 V_p ≤ C₁ ^ 2 := by
      have hsq_cont : Continuous (euclidSqFin 3) := by
        simpa [sub_zero] using (contDiff_euclidSqFin_sub 3 0).continuous
      have ht : Tendsto (fun k => euclidSqFin 3 (V_L (x_seq k))) atTop (𝓝 (euclidSqFin 3 V_p)) :=
        (hsq_cont.tendsto V_p).comp hVp_lim
      exact le_of_tendsto ht (Filter.Eventually.of_forall fun k => by
        have hxs := hball_in_UL_sdiff (hx_in_ball k)
        exact (hVL_est_of_orb (x_seq k) (hUL_sdiff_sub_WL hxs) fun θ =>
          (horb_K (φ_L (x_seq k)) ⟨hxs.1, hxs.2⟩ θ).1.1).1)
    have hp_in_UL : p ∈ U_L := by
      have hc_2r : c ∈ euclidBall3 0 (2 * r₀) := (hball_sub (mem_euclidBall3_self c hR_pos)).1
      have hR_le_2r : R ≤ 2 * r₀ := by
        by_contra hgt; push Not at hgt
        -- If `R > 2 * r₀`, pick a point in `euclidBall3 c R` outside `euclidBall3 0 (2 * r₀)`
        by_cases hc0 : c = 0
        · subst hc0
          let z : Vec3 := ![2 * r₀, 0, 0]
          have hz_in : z ∈ euclidBall3 0 R := by
            refine ⟨hR_pos, ?_⟩
            dsimp [z]; unfold euclidSqFin; simp [Fin.sum_univ_three]
            nlinarith [hr₀_pos]
          have hz_2r := (hball_sub hz_in).1.2
          dsimp [z] at hz_2r; unfold euclidSqFin at hz_2r; simp [Fin.sum_univ_three] at hz_2r
        · have hcn_pos : 0 < euclidNorm3 c :=
            lt_of_le_of_ne (euclidNorm3_nonneg c) fun h =>
              hc0 ((euclidNorm3_eq_zero_iff c).mp h.symm)
          let u : Vec3 := (euclidNorm3 c)⁻¹ • c
          let z : Vec3 := c + ((2 * r₀) • u)
          have hu_norm : euclidNorm3 u = 1 := by
            dsimp [u]; rw [euclidNorm3_smul, abs_of_pos (inv_pos.mpr hcn_pos),
              inv_mul_cancel₀ (ne_of_gt hcn_pos)]
          have hz_in : z ∈ euclidBall3 c R := by
            rw [mem_euclidBall3_iff_norm hR_pos]
            dsimp [z]; rw [add_sub_cancel_left, euclidNorm3_smul,
              abs_of_pos (by positivity : 0 < 2 * r₀), hu_norm, mul_one]
            exact hgt
          have hz_2r := (mem_euclidBall3_iff_norm (by positivity)).mp (hball_sub hz_in).1
          rw [sub_zero] at hz_2r
          have hz_eq : z = (euclidNorm3 c + 2 * r₀) • u := by
            dsimp [z, u]; ext i; simp
            have : c i = euclidNorm3 c * ((euclidNorm3 c)⁻¹ * c i) := by
              field_simp [ne_of_gt hcn_pos]
            linarith
          rw [hz_eq, euclidNorm3_smul, abs_of_pos (by positivity), hu_norm, mul_one] at hz_2r
          linarith
      have hc_lt := (mem_euclidBall3_iff_norm (by positivity)).mp hc_2r
      rw [sub_zero] at hc_lt
      have hp_norm : euclidNorm3 p ≤ 4 * r_amb := by
        have htri := euclidNorm3_triangle p c 0
        rw [sub_zero, sub_zero, hp_dist] at htri
        linarith
      exact h4r_sub_UL ((mem_euclidClosedBall3_iff_norm (by positivity)).mpr
        (by rwa [sub_zero]))
    have hVp_quad : quadForm3 (h_L p) V_p = -1 := by
      have hhL_cont : ∀ a b : Fin 3, ContinuousAt (fun y => h_L y a b) p := by
        intro a b
        have : (fun y => h_L y a b) =
            fun y => ∑ r : Fin 3, ∑ s : Fin 3,
              L r a * quotientMetric3 S (φ_L y) r s * L s b := by
          ext y; dsimp [h_L]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
        rw [this]
        have hq_Ω : φ_L p ∈ S.Ω₃ := S.Q_sub_Ω₃ (hU_amb_erg hp_in_UL).1
        refine tendsto_finsetSum univ fun r _ => tendsto_finsetSum univ fun s _ => ?_
        have hqm_ca : ContinuousAt (fun z => quotientMetric3 S z r s) (φ_L p) :=
          (contDiffOn_quotientMetric3 S r s).continuousOn.continuousAt (S.isOpen_Ω₃.mem_nhds hq_Ω)
        exact ((continuousAt_const.mul (hqm_ca.comp hφ_cd.continuous.continuousAt)).mul
          continuousAt_const)
      have hqf_tend : Tendsto (fun k => quadForm3 (h_L (x_seq k)) (V_L (x_seq k)))
          atTop (𝓝 (quadForm3 (h_L p) V_p)) := by
        unfold quadForm3 bilinForm3
        exact tendsto_finsetSum univ fun a _ => tendsto_finsetSum univ fun b _ =>
          ((((continuous_apply a).tendsto V_p).comp hVp_lim).mul
            ((hhL_cont a b).tendsto.comp hx_tend)).mul
            (((continuous_apply b).tendsto V_p).comp hVp_lim)
      have hfn_neg1 : (fun k => quadForm3 (h_L (x_seq k)) (V_L (x_seq k))) = fun _ => (-1 : ℝ) := by
        ext k
        have hxs := hball_in_UL_sdiff (hx_in_ball k)
        exact (hVL_est_of_orb (x_seq k) (hUL_sdiff_sub_WL hxs) fun θ =>
          (horb_K (φ_L (x_seq k)) ⟨hxs.1, hxs.2⟩ θ).1.1).2.2.2
      rw [hfn_neg1] at hqf_tend
      exact tendsto_nhds_unique hqf_tend tendsto_const_nhds
    -- `p_flow 0 = p`, `p_flow t ∈ H_L`, and quadratic Taylor estimate for `|t| ≤ r₀ / (2 * C₁)`
    have hp_flow0 : p_flow 0 = p := by
      have hfn0 : (fun k => Ψ_V 0 (x_seq k)) = x_seq := by
        funext k
        exact (hΨ_V_props (x_seq k) (hUL_sdiff_sub_WL (hball_in_UL_sdiff (hx_in_ball k)))).1
      have ht0 := hp_flow_lim 0
      rw [hfn0] at ht0
      exact tendsto_nhds_unique ht0 hx_tend
    have hp_flow_lip : ∀ t₁ t₂ : ℝ, euclidNorm3 (p_flow t₂ - p_flow t₁) ≤ 2 * C₁ * |t₂ - t₁| := by
      intro t₁ t₂
      have hlim_diff : Tendsto (fun k => euclidNorm3 (Ψ_V t₂ (x_seq k) - Ψ_V t₁ (x_seq k)))
          atTop (𝓝 (euclidNorm3 (p_flow t₂ - p_flow t₁))) :=
        (continuous_euclidNorm3.tendsto _).comp ((hp_flow_lim t₂).sub (hp_flow_lim t₁))
      refine le_of_tendsto hlim_diff (Filter.Eventually.of_forall fun k => ?_)
      have hxk_sdiff := hball_in_UL_sdiff (hx_in_ball k)
      have hxk_W := hUL_sdiff_sub_WL hxk_sdiff
      have hcoord : ∀ i : Fin 3,
          |(Ψ_V t₂ (x_seq k) - Ψ_V t₁ (x_seq k)) i| ≤ C₁ * |t₂ - t₁| := by
        intro i
        have hhd_s : ∀ s ∈ uIcc t₁ t₂,
            HasDerivAt (fun r => Ψ_V r (x_seq k) i) (V_L (Ψ_V s (x_seq k)) i) s :=
          fun s _ => ((hΨ_V_props (x_seq k) hxk_W).2 s).2.2.2 i
        have hbd_s : ∀ s ∈ uIcc t₁ t₂, |V_L (Ψ_V s (x_seq k)) i| ≤ C₁ := by
          intro s _
          have horb_s : ∀ α : ℝ, Φ₃ α (φ_L (Ψ_V s (x_seq k))) ∈ K_orb := fun α => by
            rw [((hΨ_V_props (x_seq k) hxk_W).2 s).1]
            exact (horb_K (φ_L (x_seq k)) ⟨hxk_sdiff.1, hxk_sdiff.2⟩ (s / ρ (φ_L (x_seq k)))).2 α
          have hv_sq := (hVL_est_of_orb (Ψ_V s (x_seq k))
            ((hΨ_V_props (x_seq k) hxk_W).2 s).2.1 horb_s).1
          have hv_norm : euclidNorm3 (V_L (Ψ_V s (x_seq k))) ≤ C₁ := by
            rw [euclidNorm3_eq_sqrt]
            exact (Real.sqrt_le_sqrt hv_sq).trans_eq (Real.sqrt_sq (by linarith [hC₁_ge]))
          have h1 := (norm_le_pi_norm (V_L (Ψ_V s (x_seq k))) i).trans (norm_pi_le_euclidNorm3 _)
          rw [Real.norm_eq_abs] at h1
          exact h1.trans hv_norm
        simpa using abs_sub_le_of_hasDerivAt_uIcc hhd_s hbd_s
      refine (euclidNorm3_le_two_mul_norm_pi _).trans ?_
      have hpi : ‖Ψ_V t₂ (x_seq k) - Ψ_V t₁ (x_seq k)‖ ≤ C₁ * |t₂ - t₁| :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
          simpa [Real.norm_eq_abs] using hcoord i
      linarith
    have hp_flow_est : ∀ t : ℝ, |t| ≤ r₀ / (2 * C₁) →
        p_flow t ∈ H_L ∧
        euclidNorm3 (p_flow t - (p + t • V_p)) ≤ 6 * C₁ ^ 2 * t ^ 2 := by
      intro t ht_le
      have hcoord_tay : ∀ i : Fin 3,
          |(p_flow t - (p + t • V_p)) i| ≤ 3 * C₁ ^ 2 * t ^ 2 := by
        intro i
        have ht_lim : Tendsto
            (fun k => |Ψ_V t (x_seq k) i - (x_seq k i + t * V_L (x_seq k) i)|)
            atTop (𝓝 |(p_flow t - (p + t • V_p)) i|) := by
          have h1 := ((continuous_apply i).tendsto (p_flow t)).comp (hp_flow_lim t)
          have h2 := ((continuous_apply i).tendsto p).comp hx_tend
          have h3 := (tendsto_const_nhds (x := t)).mul (((continuous_apply i).tendsto V_p).comp hVp_lim)
          exact continuous_abs.continuousAt.tendsto.comp (h1.sub (h2.add h3))
        exact le_of_tendsto ht_lim (Filter.Eventually.of_forall fun k =>
          (hΨ_gron_and_taylor (x_seq k) (hball_in_UL_sdiff (hx_in_ball k)) t).2.1 i)
      have hnorm_tay : euclidNorm3 (p_flow t - (p + t • V_p)) ≤ 6 * C₁ ^ 2 * t ^ 2 := by
        refine (euclidNorm3_le_two_mul_norm_pi _).trans ?_
        have hpi : ‖p_flow t - (p + t • V_p)‖ ≤ 3 * C₁ ^ 2 * t ^ 2 :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
            simpa [Real.norm_eq_abs] using hcoord_tay i
        linarith
      -- Displacement bound `euclidNorm3 (p_flow t - p) ≤ 2 * C₁ * |t| ≤ r₀` keeps `p_flow t ∈ U_L`
      have hdisp_le : euclidNorm3 (p_flow t - p) ≤ r₀ := by
        have ht_disp : Tendsto (fun k => euclidNorm3 (Ψ_V t (x_seq k) - x_seq k))
            atTop (𝓝 (euclidNorm3 (p_flow t - p))) :=
          (continuous_euclidNorm3.tendsto _).comp ((hp_flow_lim t).sub hx_tend)
        have hle_2C : euclidNorm3 (p_flow t - p) ≤ 2 * C₁ * |t| :=
          le_of_tendsto ht_disp (Filter.Eventually.of_forall fun k =>
            (hΨ_gron_and_taylor (x_seq k) (hball_in_UL_sdiff (hx_in_ball k)) t).2.2)
        have h2Ct : 2 * C₁ * |t| ≤ r₀ := by
          have hpos : 0 < 2 * C₁ := by linarith [hC₁_ge]
          have := (le_div_iff₀ hpos).mp ht_le
          linarith
        exact hle_2C.trans h2Ct
      -- Note `p ∈ closure (euclidBall3 c R) ⊆ euclidClosedBall3 0 (2 * r₀)`
      have hp_le_2r : euclidNorm3 p ≤ 2 * r₀ := by
        have hpn_tend : Tendsto (fun k => euclidNorm3 (x_seq k)) atTop (𝓝 (euclidNorm3 p)) :=
          (continuous_euclidNorm3.tendsto p).comp hx_tend
        exact le_of_tendsto hpn_tend (Filter.Eventually.of_forall fun k => by
          have h1 := (mem_euclidBall3_iff_norm (by positivity)).mp
            (hball_sub (hx_in_ball k)).1
          simpa using h1.le)
      have hpflow_in_UL : p_flow t ∈ U_L := by
        refine h4r_sub_UL ((mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_)
        rw [sub_zero]
        have htri := euclidNorm3_triangle (p_flow t) p 0
        simp only [sub_zero] at htri
        linarith [hr₀_pos, hr₀_le]
      -- `p_flow t ∈ H_L`: otherwise `p_flow t ∈ U_L \ H_L ⊆ W_L` and `Ψ_V (-t)` continuity forces `p ∈ W_L`
      have hpflow_HL : p_flow t ∈ H_L := by
        by_contra hnot_HL
        have hpt_W : p_flow t ∈ W_L := hUL_sdiff_sub_WL ⟨hpflow_in_UL, hnot_HL⟩
        have hΨ_neg_ca : ContinuousAt (Ψ_V (-t)) (p_flow t) := by
          have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec3 => Ψ_V q.1 q.2) (-t, p_flow t) :=
            hΨ_V_smooth.contDiffAt ((isOpen_univ.prod hW_L_open).mem_nhds ⟨trivial, hpt_W⟩)
          exact (hp_cd.comp (p_flow t) (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
        have hback_lim : Tendsto (fun k => Ψ_V (-t) (Ψ_V t (x_seq k))) atTop
            (𝓝 (Ψ_V (-t) (p_flow t))) :=
          hΨ_neg_ca.tendsto.comp (hp_flow_lim t)
        have hfn_id : (fun k => Ψ_V (-t) (Ψ_V t (x_seq k))) = x_seq := by
          funext k
          exact ((hΨ_V_props (x_seq k)
            (hUL_sdiff_sub_WL (hball_in_UL_sdiff (hx_in_ball k)))).2 t).2.2.1
        rw [hfn_id] at hback_lim
        have hp_eq_back : p = Ψ_V (-t) (p_flow t) := tendsto_nhds_unique hx_tend hback_lim
        have hp_W : p ∈ W_L := by
          rw [hp_eq_back]; exact ((hΨ_V_props (p_flow t) hpt_W).2 (-t)).2.1
        exact hHL_disj_WL p hp_HL hp_W
      exact ⟨hpflow_HL, hnorm_tay⟩
    -- Tangency `euclidDot3 (c - p) V_p = 0` from `|p_flow t - c|² ≥ R²` for small `t ≠ 0`
    have htang : euclidDot3 (c - p) V_p = 0 := by
      let t_max : ℝ := r₀ / (2 * C₁)
      have ht_max_pos : 0 < t_max := by dsimp [t_max]; positivity
      have hineq : ∀ t : ℝ, |t| ≤ t_max →
          2 * t * euclidDot3 (p - c) V_p +
            (C₁ ^ 2 + 12 * R * C₁ ^ 2 + 12 * C₁ ^ 3 * t_max + 36 * C₁ ^ 4 * t_max ^ 2) * t ^ 2 ≥ 0 := by
        intro t ht
        obtain ⟨hpt_H, hrem_le⟩ := hp_flow_est t ht
        have hpt_ge_R : R ^ 2 ≤ euclidSqFin 3 (p_flow t - c) := by
          by_contra hlt; push Not at hlt
          exact (hball_sub ⟨hR_pos, hlt⟩).2 hpt_H
        let rem : Vec3 := p_flow t - (p + t • V_p)
        have hrew : p_flow t - c = ((p - c) + t • V_p) + rem := by
          dsimp [rem]; abel
        rw [hrew, euclidSq3_add, euclidSq3_add, euclidSq3_smul] at hpt_ge_R
        have hpc_sq : euclidSqFin 3 (p - c) = R ^ 2 := by
          rw [← sq_euclidNorm3', hp_dist]
        have hdot1 : euclidDot3 (p - c) (t • V_p) = t * euclidDot3 (p - c) V_p := by
          unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        have hVp_norm : euclidNorm3 V_p ≤ C₁ := by
          rw [euclidNorm3_eq_sqrt]
          exact (Real.sqrt_le_sqrt hVp_sq).trans_eq (Real.sqrt_sq (by linarith [hC₁_ge]))
        have hlin_norm : euclidNorm3 ((p - c) + t • V_p) ≤ R + |t| * C₁ := by
          refine (euclidNorm3_add_le _ _).trans ?_
          rw [hp_dist, euclidNorm3_smul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hVp_norm (abs_nonneg t)) R
        have hdot2 : 2 * euclidDot3 ((p - c) + t • V_p) rem ≤
            2 * (R + t_max * C₁) * (6 * C₁ ^ 2 * t ^ 2) := by
          have hcs := le_trans (le_abs_self _) (abs_euclidDot3_le ((p - c) + t • V_p) rem)
          rw [← euclidNorm3_eq_sqrt, ← euclidNorm3_eq_sqrt] at hcs
          have h1 : euclidNorm3 ((p - c) + t • V_p) ≤ R + t_max * C₁ :=
            hlin_norm.trans (add_le_add_right
              (mul_le_mul_of_nonneg_right ht (by linarith [hC₁_ge])) R)
          have h2 := mul_le_mul h1 hrem_le (euclidNorm3_nonneg rem) (by positivity)
          linarith
        have hrem_sq : euclidSqFin 3 rem ≤ 36 * C₁ ^ 4 * t_max ^ 2 * t ^ 2 := by
          rw [← sq_euclidNorm3']
          have h1 := mul_self_le_mul_self (euclidNorm3_nonneg rem) hrem_le
          have ht2 : t ^ 2 ≤ t_max ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ht_max_pos])
          have : (6 * C₁ ^ 2 * t ^ 2) * (6 * C₁ ^ 2 * t ^ 2) =
              36 * C₁ ^ 4 * t ^ 2 * t ^ 2 := by ring
          rw [this] at h1
          calc euclidNorm3 rem ^ 2
              ≤ 36 * C₁ ^ 4 * t ^ 2 * t ^ 2 := by simpa [sq] using h1
            _ ≤ 36 * C₁ ^ 4 * t_max ^ 2 * t ^ 2 := by
                have := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ 36 * C₁ ^ 4))
                  (sq_nonneg t)
                linarith
        have hVp_t2 : t ^ 2 * euclidSqFin 3 V_p ≤ C₁ ^ 2 * t ^ 2 := by
          have := mul_le_mul_of_nonneg_left hVp_sq (sq_nonneg t)
          linarith
        rw [hpc_sq, hdot1] at hpt_ge_R
        linarith
      let K_tay : ℝ := C₁ ^ 2 + 12 * R * C₁ ^ 2 + 12 * C₁ ^ 3 * t_max + 36 * C₁ ^ 4 * t_max ^ 2
      have hK_pos : 0 < K_tay := by dsimp [K_tay]; positivity
      have hdot_le0 : euclidDot3 (p - c) V_p ≤ 0 := by
        by_contra hpos; push Not at hpos
        let t₁ : ℝ := -min t_max (euclidDot3 (p - c) V_p / K_tay)
        have hm_pos : 0 < min t_max (euclidDot3 (p - c) V_p / K_tay) :=
          lt_min ht_max_pos (div_pos hpos hK_pos)
        have ht₁_abs : |t₁| ≤ t_max := by
          dsimp [t₁]; rw [abs_neg, abs_of_pos hm_pos]; exact min_le_left _ _
        have hi := hineq t₁ ht₁_abs
        change 2 * t₁ * euclidDot3 (p - c) V_p + K_tay * t₁ ^ 2 ≥ 0 at hi
        have hKt : K_tay * (-t₁) ≤ euclidDot3 (p - c) V_p := by
          dsimp [t₁]; rw [neg_neg]
          have : min t_max (euclidDot3 (p - c) V_p / K_tay) ≤ euclidDot3 (p - c) V_p / K_tay :=
            min_le_right _ _
          linarith [(le_div_iff₀ hK_pos).mp this]
        have ht₁_neg : t₁ < 0 := by dsimp [t₁]; linarith
        nlinarith
      have hdot_ge0 : 0 ≤ euclidDot3 (p - c) V_p := by
        by_contra hneg; push Not at hneg
        let t₁ : ℝ := min t_max ((-euclidDot3 (p - c) V_p) / K_tay)
        have ht₁_pos : 0 < t₁ := lt_min ht_max_pos (div_pos (by linarith) hK_pos)
        have ht₁_abs : |t₁| ≤ t_max := by
          rw [abs_of_pos ht₁_pos]; exact min_le_left _ _
        have hi := hineq t₁ ht₁_abs
        change 2 * t₁ * euclidDot3 (p - c) V_p + K_tay * t₁ ^ 2 ≥ 0 at hi
        have hKt : K_tay * t₁ ≤ -euclidDot3 (p - c) V_p := by
          have : t₁ ≤ (-euclidDot3 (p - c) V_p) / K_tay := min_le_right _ _
          linarith [(le_div_iff₀ hK_pos).mp this]
        nlinarith
      have hpc0 : euclidDot3 (p - c) V_p = 0 := le_antisymm hdot_le0 hdot_ge0
      have : euclidDot3 (c - p) V_p = -euclidDot3 (p - c) V_p := by
        unfold euclidDot3; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
      rw [this, hpc0, neg_zero]
    exact ⟨V_p, p_flow, hV_any_seq, hVp_sq, hVp_quad, hp_flow0, hp_flow_lip, hp_flow_est, htang⟩

end TruthMines.DegenerateErgoregionKillingExtension
