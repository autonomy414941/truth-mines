module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.OuterPeriodicFlow4

/-!
# Global Exterior Rotational Symmetry via Concentric-Ball Continuation and Simply-Connected Monodromy

Completes Stage I of smooth (`C^∞`, non-analytic) 4D rotating degenerate vacuum black hole
uniqueness by continuing `G.Z` from `stationaryCylinder4 G.W_ext` across the entire exterior
spacetime `E = ℝ × S.toExterior.Q`:

1. **Euclidean Spatial Balls & Stationary Commutator Propagation
   (`killing_eq_on_connected_cyl_of_agree_on_open4`, `isKillingField4_lieBracket_stationary4`,
   `commutes_stationary_on_connected_of_open_sub4`)**:
   Establishes smoothness, convexity, and connectedness of Euclidean 3-balls `euclidBall3 c r`,
   and proves that for any Killing vector field `X` on `stationaryCylinder4 V`, `[T, X] = ∂₀ X`
   is itself a Killing vector field on `stationaryCylinder4 V`, so `[T, X] = 0` propagates
   automatically across connected spatial domains from any nonempty open subset.
2. **Concentric-Ball `[T, Z] = 0` Carleman Continuation on `{g(T, T) < 0}`
   (`timelike_concentric_ball_killing_extension4`, `timelike_local_killing_ball_extension4`)**:
   Combines `vacuous_strict_T_null_convex_on_timelike4`,
   `local_killing_extension_of_strict_T_null_convex`, and `compact_slice_local_killing_gluing4`
   across concentric spheres `euclidSphere3 q₀ r` to extend any `T`-commuting Killing germ from
   any sub-ball `euclidBall3 q₁ r₁ ⊆ euclidBall3 q₀ R₀` to `euclidBall3 q₀ R₀` whenever
   `euclidBall3 q₀ (3 R₀) ⊆ {q ∈ Q | g_{(0, q)}(T, T) < 0}`.
3. **Two-Chart Stereographic Contraction & `N × N` Grid Monodromy on `exteriorBall3 1 ≅ Q`
   (`global_killing_from_local_ball_extension4`, `global_smooth_exterior_axisymmetry_of_ball_ext4`)**:
   Uses the 4-ball Diamond Lemma on an `N × N` homotopy grid over the two contractible stereographic
   charts `U_+ = exteriorBall3 1 \ (-∞, -1] e₀` and `U_- = exteriorBall3 1 \ [1, ∞) e₀` (whose
   intersection `U_+ ∩ U_-` is connected and meets the inner collar sphere `‖u‖ = r_base`) to glue
   locally continued Killing germs into a single-valued global smooth `T`-commuting Killing field
   `Z` on `E` agreeing with `G.Z` on `stationaryCylinder4 G.W_ext`, then invokes
   `exists_outer_periodic_killing_flow4` and `globalSmoothExteriorAxisymmetry_of_global_periodic_flow`
   to produce `GlobalSmoothExteriorAxisymmetry4 S`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Euclidean 3-balls, convexity, and stationary Killing commutator propagation -/

/-- Open Euclidean 3-ball `{q ∈ ℝ³ | ‖q - c‖₂² < r²}`. -/
def euclidBall3 (c : Vec3) (r : ℝ) : Set Vec3 :=
  {q : Vec3 | euclidNormSq3 (q - c) < r ^ 2}

/-- Closed Euclidean 3-ball `{q ∈ ℝ³ | ‖q - c‖₂² ≤ r²}`. -/
def euclidClosedBall3 (c : Vec3) (r : ℝ) : Set Vec3 :=
  {q : Vec3 | euclidNormSq3 (q - c) ≤ r ^ 2}

/-- Euclidean 2-sphere `{q ∈ ℝ³ | ‖q - c‖₂² = r²}`. -/
def euclidSphere3 (c : Vec3) (r : ℝ) : Set Vec3 :=
  {q : Vec3 | euclidNormSq3 (q - c) = r ^ 2}

lemma isOpen_euclidBall3 (c : Vec3) (r : ℝ) : IsOpen (euclidBall3 c r) :=
  isOpen_lt (continuous_euclidNormSq3.comp (continuous_id.sub continuous_const)) continuous_const

lemma isClosed_euclidClosedBall3 (c : Vec3) (r : ℝ) : IsClosed (euclidClosedBall3 c r) :=
  isClosed_le (continuous_euclidNormSq3.comp (continuous_id.sub continuous_const)) continuous_const

lemma isClosed_euclidSphere3 (c : Vec3) (r : ℝ) : IsClosed (euclidSphere3 c r) :=
  isClosed_eq (continuous_euclidNormSq3.comp (continuous_id.sub continuous_const)) continuous_const

lemma mem_euclidBall3_self (c : Vec3) {r : ℝ} (hr : 0 < r) : c ∈ euclidBall3 c r := by
  change euclidNormSq3 (c - c) < r ^ 2
  have h0 : euclidNormSq3 (c - c) = 0 := by unfold euclidNormSq3; simp
  rw [h0]
  exact sq_pos_of_pos hr

lemma euclidBall3_mono (c : Vec3) {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    euclidBall3 c r₁ ⊆ euclidBall3 c r₂ := by
  intro q hq
  change euclidNormSq3 (q - c) < r₂ ^ 2
  have hlt : euclidNormSq3 (q - c) < r₁ ^ 2 := hq
  nlinarith

lemma euclidBall3_subset_euclidClosedBall3 (c : Vec3) (r : ℝ) :
    euclidBall3 c r ⊆ euclidClosedBall3 c r := by
  intro q hq
  change euclidNormSq3 (q - c) ≤ r ^ 2
  have hlt : euclidNormSq3 (q - c) < r ^ 2 := hq
  exact le_of_lt hlt

lemma euclidClosedBall3_subset_euclidBall3 (c : Vec3) {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h : r₁ < r₂) :
    euclidClosedBall3 c r₁ ⊆ euclidBall3 c r₂ := by
  intro q hq
  change euclidNormSq3 (q - c) < r₂ ^ 2
  have hle : euclidNormSq3 (q - c) ≤ r₁ ^ 2 := hq
  nlinarith

lemma euclidNorm3_sub_lt_iff_mem_euclidBall3 {c q : Vec3} {r : ℝ} (hr : 0 < r) :
    euclidNorm3 (q - c) < r ↔ q ∈ euclidBall3 c r := by
  constructor
  · intro h
    change euclidNormSq3 (q - c) < r ^ 2
    have hnn : 0 ≤ euclidNorm3 (q - c) := euclidNorm3_nonneg _
    rw [← sq_euclidNorm3]
    nlinarith
  · intro h
    change euclidNormSq3 (q - c) < r ^ 2 at h
    rw [← Real.sqrt_sq (le_of_lt hr)]
    exact Real.sqrt_lt_sqrt (euclidNormSq3_nonneg _) h

lemma euclidNorm3_neg3 (v : Vec3) : euclidNorm3 (-v) = euclidNorm3 v := by
  unfold euclidNorm3 euclidNormSq3; simp

lemma euclidNorm3_smul_nonneg3 {a : ℝ} (ha : 0 ≤ a) (v : Vec3) :
    euclidNorm3 (a • v) = a * euclidNorm3 v := by
  unfold euclidNorm3
  rw [euclidNormSq3_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

lemma convex_euclidBall3 (c : Vec3) {r : ℝ} (hr : 0 < r) : Convex ℝ (euclidBall3 c r) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rw [← euclidNorm3_sub_lt_iff_mem_euclidBall3 hr] at hq₁ hq₂ ⊢
  have hcomb : (a • q₁ + b • q₂) - c = a • (q₁ - c) + b • (q₂ - c) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * q₁ i + b * q₂ i - c i
        = a * q₁ i + b * q₂ i - (a + b) * c i := by rw [hab, one_mul]
      _ = a * (q₁ i - c i) + b * (q₂ i - c i) := by ring
  rw [hcomb]
  calc euclidNorm3 (a • (q₁ - c) + b • (q₂ - c))
      ≤ euclidNorm3 (a • (q₁ - c)) + euclidNorm3 (b • (q₂ - c)) := euclidNorm3_add_le _ _
    _ = a * euclidNorm3 (q₁ - c) + b * euclidNorm3 (q₂ - c) := by
        rw [euclidNorm3_smul_nonneg3 ha, euclidNorm3_smul_nonneg3 hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb_pos : 0 < b := by linarith
          nlinarith
        · nlinarith
    _ = r := by rw [← add_mul, hab, one_mul]

lemma isConnected_euclidBall3 (c : Vec3) {r : ℝ} (hr : 0 < r) :
    IsConnected (euclidBall3 c r) :=
  (convex_euclidBall3 c hr).isConnected ⟨c, mem_euclidBall3_self c hr⟩

lemma isCompact_euclidClosedBall3 (c : Vec3) {r : ℝ} (_hr : 0 ≤ r) :
    IsCompact (euclidClosedBall3 c r) := by
  have him : euclidClosedBall3 c r = (fun u : Vec3 => u + c) '' closedShell3 0 r := by
    ext q
    constructor
    · intro hq
      refine ⟨q - c, ⟨by simp [zero_pow two_ne_zero, euclidNormSq3_nonneg], hq⟩, sub_add_cancel q c⟩
    · rintro ⟨u, hu, rfl⟩
      change euclidNormSq3 ((u + c) - c) ≤ r ^ 2
      simpa using hu.2
  rw [him]
  exact (isCompact_closedShell3 0 r).image (continuous_id.add continuous_const)

lemma isCompact_euclidSphere3 (c : Vec3) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (euclidSphere3 c r) :=
  (isCompact_euclidClosedBall3 c hr).of_isClosed_subset (isClosed_euclidSphere3 c r)
    fun _ hq => le_of_eq hq

lemma euclidSphere3_subset_closure_euclidBall3 (c : Vec3) {r : ℝ} (hr : 0 < r) :
    euclidSphere3 c r ⊆ closure (euclidBall3 c r) := by
  intro q hq
  rw [mem_closure_iff_seq_limit]
  let seq : ℕ → Vec3 := fun n => c + ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • (q - c)
  refine ⟨seq, fun n => ?_, ?_⟩
  · change euclidNormSq3 (seq n - c) < r ^ 2
    have hsub : seq n - c = ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • (q - c) := by
      dsimp [seq]; abel
    rw [hsub, euclidNormSq3_smul, hq]
    have hN : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hsq : ((1 : ℝ) - 1 / ((n : ℝ) + 2)) ^ 2 < 1 := by nlinarith
    nlinarith [sq_pos_of_pos hr]
  · rw [tendsto_pi_nhds]
    intro i
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have h2 := (tendsto_const_nhds (x := c i)).add (h1.mul_const (q i - c i))
    simpa [seq] using h2

/-- Triangle inclusions for Euclidean 3-balls: if `c₁ ∈ euclidBall3 c₀ R` (`R > 0`), then
`euclidBall3 c₀ R ⊆ euclidBall3 c₁ (2 R)` and `euclidBall3 c₁ (2 R) ⊆ euclidBall3 c₀ (3 R)`. -/
lemma euclidBall3_double_triple_inclusion
    {c₀ c₁ : Vec3} {R : ℝ} (hR : 0 < R) (hc₁ : c₁ ∈ euclidBall3 c₀ R) :
    euclidBall3 c₀ R ⊆ euclidBall3 c₁ (2 * R) ∧
    euclidBall3 c₁ (2 * R) ⊆ euclidBall3 c₀ (3 * R) := by
  have hd_c : euclidNorm3 (c₁ - c₀) < R :=
    (euclidNorm3_sub_lt_iff_mem_euclidBall3 hR).mpr hc₁
  have hd_c' : euclidNorm3 (c₀ - c₁) < R := by
    have : c₀ - c₁ = -(c₁ - c₀) := by abel
    rw [this, euclidNorm3_neg3]; exact hd_c
  constructor
  · intro q hq
    rw [← euclidNorm3_sub_lt_iff_mem_euclidBall3 (by linarith)]
    have hqd : euclidNorm3 (q - c₀) < R :=
      (euclidNorm3_sub_lt_iff_mem_euclidBall3 hR).mpr hq
    have hsplit : q - c₁ = (q - c₀) + (c₀ - c₁) := by abel
    rw [hsplit]
    linarith [euclidNorm3_add_le (q - c₀) (c₀ - c₁)]
  · intro q hq
    rw [← euclidNorm3_sub_lt_iff_mem_euclidBall3 (by linarith)]
    have hqd : euclidNorm3 (q - c₁) < 2 * R :=
      (euclidNorm3_sub_lt_iff_mem_euclidBall3 (by linarith)).mpr hq
    have hsplit : q - c₀ = (q - c₁) + (c₁ - c₀) := by abel
    rw [hsplit]
    linarith [euclidNorm3_add_le (q - c₁) (c₁ - c₀)]

/-- Every point of an open set `U ⊆ Vec3` admits an open Euclidean 3-ball `euclidBall3 q₀ r ⊆ U`. -/
lemma exists_euclidBall3_subset_of_isOpen
    {U : Set Vec3} (hU : IsOpen U) {q₀ : Vec3} (hq₀ : q₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ euclidBall3 q₀ r ⊆ U := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  refine ⟨r, hr_pos, fun q hq => hr_sub ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
  intro i
  rw [Real.dist_eq]
  have hle : (q i - q₀ i) ^ 2 ≤ euclidNormSq3 (q - q₀) := by
    unfold euclidNormSq3
    exact Finset.single_le_sum (fun j _ => sq_nonneg (q j - q₀ j)) (Finset.mem_univ i)
  have hlt : (q i - q₀ i) ^ 2 < r ^ 2 := lt_of_le_of_lt hle hq
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hr_pos)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt

/-- Any two Killing vector fields on `stationaryCylinder4 V` (`V ⊆ S₀.Ω₃` open and connected) that
agree on `stationaryCylinder4 V_sub` for a nonempty open `V_sub ⊆ V` agree throughout
`stationaryCylinder4 V`. -/
lemma killing_eq_on_connected_cyl_of_agree_on_open4
    (S₀ : RotatingDegenerateVacuumExterior4)
    {V V_sub : Set Vec3} (hV_open : IsOpen V) (hV_conn : IsConnected V) (hV_sub_Ω : V ⊆ S₀.Ω₃)
    (hsub_open : IsOpen V_sub) (hsub_ne : V_sub.Nonempty) (hsub_V : V_sub ⊆ V)
    {Z₁ Z₂ : VecField4}
    (hZ₁ : IsKillingField4 Z₁ S₀.g (stationaryCylinder4 V))
    (hZ₂ : IsKillingField4 Z₂ S₀.g (stationaryCylinder4 V))
    (hagree : ∀ x ∈ stationaryCylinder4 V_sub, Z₁ x = Z₂ x) :
    ∀ x ∈ stationaryCylinder4 V, Z₁ x = Z₂ x := by
  let U : Set Vec4 := stationaryCylinder4 V
  have hU_open : IsOpen U := isOpen_stationaryCylinder4 hV_open
  have hU_conn : IsConnected U := isConnected_stationaryCylinder4 hV_conn
  have hU_sub_Ω : U ⊆ stationaryCylinder4 S₀.Ω₃ := fun _ hx => hV_sub_Ω hx
  have hgΩ := S₀.vacuum.toIsSmoothLorentzianMetric4
  have hgU : IsSmoothLorentzianMetric4 S₀.g U :=
    ⟨hU_open, fun a b => (hgΩ.smooth a b).mono hU_sub_Ω,
     fun x hx => hgΩ.lorentzian x (hU_sub_Ω hx)⟩
  obtain ⟨q₀, hq₀⟩ := hsub_ne
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀_sub : p₀ ∈ stationaryCylinder4 V_sub :=
    (mem_stationaryCylinder4_spacetimePoint4 V_sub 0 q₀).mpr hq₀
  have hp₀_U : p₀ ∈ U := hsub_V hp₀_sub
  have hev : Z₁ =ᶠ[nhds p₀] Z₂ := by
    filter_upwards [(isOpen_stationaryCylinder4 hsub_open).mem_nhds hp₀_sub] with y hy
    exact hagree y hy
  have hcov : ∀ a b : Fin 4, covDerivCovec4 S₀.g Z₁ p₀ a b = covDerivCovec4 S₀.g Z₂ p₀ a b := by
    intro a b
    unfold covDerivCovec4
    have hev_low : covectorLower4 S₀.g Z₁ =ᶠ[nhds p₀] covectorLower4 S₀.g Z₂ :=
      hev.mono fun y hy => by unfold covectorLower4; rw [hy]
    rw [pderiv4_eq_of_eventuallyEq (hev_low.mono fun y hy => congr_fun hy b) a]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [congr_fun hev_low.self_of_nhds σ]
  exact killing_eq_on_connected_of_jet_eq hgU hU_conn.isPreconnected hZ₁ hZ₂ hp₀_U
    hev.self_of_nhds hcov

/-- If `X` is a Killing vector field on `stationaryCylinder4 V` (`V ⊆ S₀.Ω₃` open), then
`[T, X] = lieBracket4 stationaryVec4 X` is also a Killing vector field on `stationaryCylinder4 V`. -/
lemma isKillingField4_lieBracket_stationary4
    (S₀ : RotatingDegenerateVacuumExterior4)
    {V : Set Vec3} (hV_open : IsOpen V) (hV_sub_Ω : V ⊆ S₀.Ω₃)
    {X : VecField4} (hX : IsKillingField4 X S₀.g (stationaryCylinder4 V)) :
    IsKillingField4 (lieBracket4 stationaryVec4 X) S₀.g (stationaryCylinder4 V) := by
  let U : Set Vec4 := stationaryCylinder4 V
  have hU_open : IsOpen U := isOpen_stationaryCylinder4 hV_open
  have hU_Ω : IsOpen (stationaryCylinder4 S₀.Ω₃) := isOpen_stationaryCylinder4 S₀.isOpen_Ω₃
  have hbracket_eq : ∀ x : Vec4, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 X x μ = pderiv4 0 (fun y => X y μ) x := by
    intro x μ
    unfold lieBracket4 stationaryVec4
    simp only [basisVec4_apply, pderiv4_const, mul_zero, sub_zero,
      Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul]
    norm_num
  have hsmooth : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lieBracket4 stationaryVec4 X x μ) U := by
    intro μ
    have hcd := contDiffOn_pderiv4_top 0 hU_open (hX.smooth μ)
    exact hcd.congr fun x _ => hbracket_eq x μ
  refine ⟨hsmooth, fun x hx a b => ?_⟩
  have hxΩ : x ∈ stationaryCylinder4 S₀.Ω₃ := hV_sub_Ω hx
  have hpg0 : ∀ y ∈ stationaryCylinder4 S₀.Ω₃, ∀ μ ν : Fin 4,
      pderiv4 0 (fun z => S₀.g z μ ν) y = 0 := by
    intro y hy μ ν
    have hk := S₀.stationary_killing.killing y hy μ ν
    unfold lieDerivMetric4 stationaryVec4 at hk
    simp only [basisVec4_apply, pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero,
      Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at hk
    norm_num at hk
    exact hk
  have hp2g0 : ∀ ρ μ ν : Fin 4,
      pderiv4 0 (pderiv4 ρ (fun z => S₀.g z μ ν)) x = 0 := by
    intro ρ μ ν
    have hcd2 : ContDiffAt ℝ 2 (fun z => S₀.g z μ ν) x :=
      ((S₀.vacuum.smooth μ ν).contDiffAt (hU_Ω.mem_nhds hxΩ)).of_le (by simp)
    rw [pderiv4_comm 0 ρ hcd2]
    have hev0 : pderiv4 0 (fun z => S₀.g z μ ν) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hU_Ω.mem_nhds hxΩ] with y hy
      exact hpg0 y hy μ ν
    rw [pderiv4_eq_of_eventuallyEq hev0 ρ, pderiv4_const]
  -- Differentiate `y ↦ lieDerivMetric4 X S₀.g y a b = 0` along `∂₀` at `x`.
  have hev_lie : (fun y => lieDerivMetric4 X S₀.g y a b) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [hU_open.mem_nhds hx] with y hy
    exact hX.killing y hy a b
  have h0_lie : pderiv4 0 (fun y => lieDerivMetric4 X S₀.g y a b) x = 0 := by
    rw [pderiv4_eq_of_eventuallyEq hev_lie 0, pderiv4_const]
  have hX_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => X z μ) x := fun μ =>
    (((hX.smooth μ).contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hpX_d : ∀ ν μ : Fin 4, DifferentiableAt ℝ (pderiv4 ν (fun z => X z μ)) x := fun ν μ =>
    (((contDiffOn_pderiv4_top ν hU_open (hX.smooth μ)).contDiffAt
      (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hg_d : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => S₀.g z μ ν) x := fun μ ν =>
    (((S₀.vacuum.smooth μ ν).contDiffAt (hU_Ω.mem_nhds hxΩ)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hpg_d : ∀ ρ μ ν : Fin 4, DifferentiableAt ℝ (pderiv4 ρ (fun z => S₀.g z μ ν)) x :=
    fun ρ μ ν =>
      (((contDiffOn_pderiv4_top ρ hU_Ω (S₀.vacuum.smooth μ ν)).contDiffAt
        (hU_Ω.mem_nhds hxΩ)).of_le (by simp)).differentiableAt one_ne_zero
  have hpX_comm : ∀ ν μ : Fin 4,
      pderiv4 0 (pderiv4 ν (fun z => X z μ)) x =
        pderiv4 ν (fun y => lieBracket4 stationaryVec4 X y μ) x := by
    intro ν μ
    have hcd2 : ContDiffAt ℝ 2 (fun z => X z μ) x :=
      ((hX.smooth μ).contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)
    rw [pderiv4_comm 0 ν hcd2]
    have hev_br : pderiv4 0 (fun z => X z μ) =ᶠ[nhds x]
        fun y => lieBracket4 stationaryVec4 X y μ :=
      Eventually.of_forall fun y => (hbracket_eq y μ).symm
    exact pderiv4_eq_of_eventuallyEq hev_br ν
  -- Expand `pderiv4 0 (fun y => lieDerivMetric4 X S₀.g y a b) x`:
  let f1 : Vec4 → ℝ := fun y => ∑ μ : Fin 4, X y μ * pderiv4 μ (fun z => S₀.g z a b) y
  let f2 : Vec4 → ℝ := fun y => ∑ ρ : Fin 4, S₀.g y ρ b * pderiv4 a (fun z => X z ρ) y
  let f3 : Vec4 → ℝ := fun y => ∑ ρ : Fin 4, S₀.g y a ρ * pderiv4 b (fun z => X z ρ) y
  have hlie_def : (fun y => lieDerivMetric4 X S₀.g y a b) = fun y => (f1 y + f2 y) + f3 y := rfl
  rw [hlie_def] at h0_lie
  have hsum1 : pderiv4 0 f1 x =
      ∑ μ : Fin 4, lieBracket4 stationaryVec4 X x μ * pderiv4 μ (fun z => S₀.g z a b) x := by
    dsimp only [f1]
    rw [pderiv4_sum univ (fun μ _ => (hX_d μ).fun_mul (hpg_d μ a b)) 0]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_mul (hX_d μ) (hpg_d μ a b) 0, hp2g0 μ a b, mul_zero, add_zero, hbracket_eq x μ]
  have hsum2 : pderiv4 0 f2 x =
      ∑ ρ : Fin 4, S₀.g x ρ b * pderiv4 a (fun y => lieBracket4 stationaryVec4 X y ρ) x := by
    dsimp only [f2]
    rw [pderiv4_sum univ (fun ρ _ => (hg_d ρ b).fun_mul (hpX_d a ρ)) 0]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hg_d ρ b) (hpX_d a ρ) 0, hpg0 x hxΩ ρ b, zero_mul, zero_add, hpX_comm a ρ]
  have hsum3 : pderiv4 0 f3 x =
      ∑ ρ : Fin 4, S₀.g x a ρ * pderiv4 b (fun y => lieBracket4 stationaryVec4 X y ρ) x := by
    dsimp only [f3]
    rw [pderiv4_sum univ (fun ρ _ => (hg_d a ρ).fun_mul (hpX_d b ρ)) 0]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hg_d a ρ) (hpX_d b ρ) 0, hpg0 x hxΩ a ρ, zero_mul, zero_add, hpX_comm b ρ]
  have hd1 : DifferentiableAt ℝ f1 x :=
    DifferentiableAt.fun_sum fun μ _ => (hX_d μ).fun_mul (hpg_d μ a b)
  have hd2 : DifferentiableAt ℝ f2 x :=
    DifferentiableAt.fun_sum fun ρ _ => (hg_d ρ b).fun_mul (hpX_d a ρ)
  have hd3 : DifferentiableAt ℝ f3 x :=
    DifferentiableAt.fun_sum fun ρ _ => (hg_d a ρ).fun_mul (hpX_d b ρ)
  rw [pderiv4_add (hd1.fun_add hd2) hd3 0, pderiv4_add hd1 hd2 0, hsum1, hsum2, hsum3] at h0_lie
  simpa [lieDerivMetric4] using h0_lie

/-- If `X` is Killing on connected `stationaryCylinder4 V` (`V ⊆ S₀.Ω₃` open and connected) and
`[T, X] = 0` on `stationaryCylinder4 V_sub` for some nonempty open `V_sub ⊆ V`, then `[T, X] = 0`
throughout `stationaryCylinder4 V`. -/
lemma commutes_stationary_on_connected_of_open_sub4
    (S₀ : RotatingDegenerateVacuumExterior4)
    {V V_sub : Set Vec3} (hV_open : IsOpen V) (hV_conn : IsConnected V) (hV_sub_Ω : V ⊆ S₀.Ω₃)
    (hsub_open : IsOpen V_sub) (hsub_ne : V_sub.Nonempty) (hsub_V : V_sub ⊆ V)
    {X : VecField4} (hX : IsKillingField4 X S₀.g (stationaryCylinder4 V))
    (hcomm_sub : ∀ x ∈ stationaryCylinder4 V_sub, lieBracket4 stationaryVec4 X x = 0) :
    ∀ x ∈ stationaryCylinder4 V, lieBracket4 stationaryVec4 X x = 0 := by
  have hzero_kill : IsKillingField4 (fun _ => (0 : Vec4)) S₀.g (stationaryCylinder4 V) :=
    ⟨fun _ => contDiffOn_const, fun _ _ _ _ => by
      unfold lieDerivMetric4; simp [pderiv4_const]⟩
  exact killing_eq_on_connected_cyl_of_agree_on_open4 S₀ hV_open hV_conn hV_sub_Ω
    hsub_open hsub_ne hsub_V
    (isKillingField4_lieBracket_stationary4 S₀ hV_open hV_sub_Ω hX)
    hzero_kill hcomm_sub

/-! ### 2. Concentric-ball `[T, Z] = 0` Carleman continuation on `{g(T, T) < 0}` -/

/-- Spatial outer timelike region `{q ∈ S₀.Q | g_{(0, q)}(T, T) < 0}`. -/
def outerTimelikeRegion3 (S₀ : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  {q ∈ S₀.Q | killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q) < 0}

lemma isOpen_outerTimelikeRegion3 (S₀ : RotatingDegenerateVacuumExterior4) :
    IsOpen (outerTimelikeRegion3 S₀) := by
  have hpt_cont : Continuous (spacetimePoint4 0) :=
    contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
  have hkn_eq : (fun q : Vec3 => killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q)) =
      fun q : Vec3 => S₀.g (spacetimePoint4 0 q) 0 0 := by
    ext q; exact S₀.killingNorm_stationary_eq_g00 (spacetimePoint4 0 q)
  have hc : ContinuousOn (fun q : Vec3 => killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q))
      S₀.Q := by
    rw [hkn_eq]
    exact ((S₀.vacuum.smooth 0 0).continuousOn.mono
      (fun _ hx => S₀.Q_sub_Ω₃ hx)).comp hpt_cont.continuousOn
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq
  exact hc.isOpen_inter_preimage S₀.isOpen_Q isOpen_Iio

lemma killingNorm_stationary_neg_on_outerTimelikeRegion3
    (S₀ : RotatingDegenerateVacuumExterior4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 (outerTimelikeRegion3 S₀)) :
    killingNorm4 stationaryVec4 S₀.g x < 0 := by
  have hq : spatialProj4 x ∈ outerTimelikeRegion3 S₀ := hx
  have hdecomp : spacetimePoint4 (x 0) (spatialProj4 x) = x := by
    ext μ; refine Fin.cases ?_ ?_ μ <;> simp [spacetimePoint4, spatialProj4]
  rw [← hdecomp, S₀.killingNorm_stationary_spacetimePoint4_eq (S₀.Q_sub_Ω₃ hq.1) (x 0)]
  exact hq.2

lemma Q_eq_W_ext_union_outerTimelikeRegion3
    (S₀ : RotatingDegenerateVacuumExterior4)
    (G : GlobalErgoregionKillingExtension4 S₀) :
    S₀.Q = G.W_ext ∪ outerTimelikeRegion3 S₀ := by
  ext q
  constructor
  · intro hq
    by_cases hneg : killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q) < 0
    · exact Or.inr ⟨hq, hneg⟩
    · refine Or.inl ?_
      have hcl : spacetimePoint4 0 q ∈ S₀.closedErgoregion :=
        ⟨(mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq, not_lt.mp hneg⟩
      exact G.closed_ergoregion_sub_ext hcl
  · rintro (hW | hT)
    · exact G.W_ext_sub_Q hW
    · exact hT.1

/-- Concentric Euclidean-ball `[T, Z] = 0` Killing continuation on `outerTimelikeRegion3 S₀`:
if `0 < r_in ≤ R` and `euclidBall3 q₀ R ⊆ outerTimelikeRegion3 S₀`, any `T`-commuting Killing
vector field `Z_in` on `stationaryCylinder4 (euclidBall3 q₀ r_in)` extends to a `T`-commuting
Killing vector field on `stationaryCylinder4 (euclidBall3 q₀ R)`. -/
theorem timelike_concentric_ball_killing_extension4
    (S₀ : RotatingDegenerateVacuumExterior4)
    {q₀ : Vec3} {r_in R : ℝ} (hr_in : 0 < r_in) (hR_ge : r_in ≤ R)
    (hB_sub : euclidBall3 q₀ R ⊆ outerTimelikeRegion3 S₀)
    {Z_in : VecField4}
    (hZ_kill : IsKillingField4 Z_in S₀.g (stationaryCylinder4 (euclidBall3 q₀ r_in)))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in),
      lieBracket4 stationaryVec4 Z_in x = 0) :
    ∃ Z_out : VecField4,
      IsKillingField4 Z_out S₀.g (stationaryCylinder4 (euclidBall3 q₀ R)) ∧
      (∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ R),
        lieBracket4 stationaryVec4 Z_out x = 0) ∧
      (∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in), Z_out x = Z_in x) := by
  classical
  rcases eq_or_lt_of_le hR_ge with rfl | hlt_R
  · exact ⟨Z_in, hZ_kill, hZ_comm, fun _ _ => rfl⟩
  let IsExtAt : ℝ → VecField4 → Prop := fun r Z_r =>
    IsKillingField4 Z_r S₀.g (stationaryCylinder4 (euclidBall3 q₀ r)) ∧
    (∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r), lieBracket4 stationaryVec4 Z_r x = 0) ∧
    (∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in), Z_r x = Z_in x)
  let I_reach : Set ℝ := {r ∈ Icc r_in R | ∃ Z_r : VecField4, IsExtAt r Z_r}
  have hr_in_mem : r_in ∈ I_reach := ⟨⟨le_rfl, hR_ge⟩, Z_in, hZ_kill, hZ_comm, fun _ _ => rfl⟩
  have hI_bdd : BddAbove I_reach := ⟨R, fun _ hr => hr.1.2⟩
  have hI_down : ∀ {r₁ r₂ : ℝ}, r_in ≤ r₁ → r₁ ≤ r₂ → r₂ ∈ I_reach → r₁ ∈ I_reach := by
    intro r₁ r₂ hr₁ h12 ⟨hr₂_Icc, Z₂, hZ₂_k, hZ₂_c, hZ₂_a⟩
    have hsub : stationaryCylinder4 (euclidBall3 q₀ r₁) ⊆
        stationaryCylinder4 (euclidBall3 q₀ r₂) :=
      fun _ hx => euclidBall3_mono q₀ (le_of_lt (lt_of_lt_of_le hr_in hr₁)) h12 hx
    exact ⟨⟨hr₁, le_trans h12 hr₂_Icc.2⟩, Z₂,
      ⟨fun μ => (hZ₂_k.smooth μ).mono hsub,
       fun x hx a b => hZ₂_k.killing x (hsub hx) a b⟩,
      fun x hx => hZ₂_c x (hsub hx), hZ₂_a⟩
  have hext_unique : ∀ {r₁ r₂ : ℝ} {Z₁ Z₂ : VecField4},
      r_in ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ R → IsExtAt r₁ Z₁ → IsExtAt r₂ Z₂ →
      ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r₁), Z₁ x = Z₂ x := by
    intro r₁ r₂ Z₁ Z₂ hr₁ h12 hr₂ h1 h2
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr_in hr₁
    have hsub12 : stationaryCylinder4 (euclidBall3 q₀ r₁) ⊆
        stationaryCylinder4 (euclidBall3 q₀ r₂) :=
      fun _ hx => euclidBall3_mono q₀ (le_of_lt hr₁_pos) h12 hx
    have hsub_in1 : euclidBall3 q₀ r_in ⊆ euclidBall3 q₀ r₁ :=
      euclidBall3_mono q₀ (le_of_lt hr_in) hr₁
    have hB1_Ω : euclidBall3 q₀ r₁ ⊆ S₀.Ω₃ :=
      fun q hq => S₀.Q_sub_Ω₃
        (hB_sub (euclidBall3_mono q₀ (le_of_lt hr₁_pos) (le_trans h12 hr₂) hq)).1
    exact killing_eq_on_connected_cyl_of_agree_on_open4 S₀
      (isOpen_euclidBall3 q₀ r₁) (isConnected_euclidBall3 q₀ hr₁_pos) hB1_Ω
      (isOpen_euclidBall3 q₀ r_in) ⟨q₀, mem_euclidBall3_self q₀ hr_in⟩ hsub_in1
      h1.1 ⟨fun μ => (h2.1.smooth μ).mono hsub12, fun x hx a b => h2.1.killing x (hsub12 hx) a b⟩
      fun x hx => (h1.2.2 x hx).trans (h2.2.2 x hx).symm
  let s_star : ℝ := sSup I_reach
  have hs_ge_in : r_in ≤ s_star := le_csSup hI_bdd hr_in_mem
  have hs_le_R : s_star ≤ R := csSup_le ⟨r_in, hr_in_mem⟩ fun _ hr => hr.1.2
  have hs_pos : 0 < s_star := lt_of_lt_of_le hr_in hs_ge_in
  -- Step 1: `s_star ∈ I_reach` by gluing `Z_r` across `r ∈ [r_in, s_star)`.
  have hs_mem : s_star ∈ I_reach := by
    rcases eq_or_lt_of_le hs_ge_in with h_eq | h_lt
    · rwa [← h_eq]
    · have hall_lt : ∀ r ∈ Ico r_in s_star, ∃ Z_r : VecField4, IsExtAt r Z_r := by
        intro r hr
        obtain ⟨r', hr'_mem, hr_lt_r'⟩ := exists_lt_of_lt_csSup ⟨r_in, hr_in_mem⟩ hr.2
        exact (hI_down hr.1 (le_of_lt hr_lt_r') hr'_mem).2
      let Z_rad : ℝ → VecField4 := fun r =>
        if hr : r ∈ Ico r_in s_star then Classical.choose (hall_lt r hr) else Z_in
      have hZ_rad_spec : ∀ {r : ℝ} (hr : r ∈ Ico r_in s_star), IsExtAt r (Z_rad r) := by
        intro r hr
        simp only [Z_rad, hr, ↓reduceDIte]
        exact Classical.choose_spec (hall_lt r hr)
      let radOf : Vec3 → ℝ := fun q => (max r_in (euclidNorm3 (q - q₀)) + s_star) / 2
      have hrad_mem : ∀ {q : Vec3}, q ∈ euclidBall3 q₀ s_star →
          radOf q ∈ Ico r_in s_star ∧ q ∈ euclidBall3 q₀ (radOf q) := by
        intro q hq
        have hd : euclidNorm3 (q - q₀) < s_star :=
          (euclidNorm3_sub_lt_iff_mem_euclidBall3 hs_pos).mpr hq
        have hmax_lt : max r_in (euclidNorm3 (q - q₀)) < s_star := max_lt h_lt hd
        have hmax_ge1 : r_in ≤ max r_in (euclidNorm3 (q - q₀)) := le_max_left _ _
        have hmax_ge2 : euclidNorm3 (q - q₀) ≤ max r_in (euclidNorm3 (q - q₀)) := le_max_right _ _
        have h1 : r_in ≤ radOf q := by dsimp [radOf]; linarith
        have h2 : radOf q < s_star := by dsimp [radOf]; linarith
        have h3 : euclidNorm3 (q - q₀) < radOf q := by dsimp [radOf]; linarith
        exact ⟨⟨h1, h2⟩,
          (euclidNorm3_sub_lt_iff_mem_euclidBall3 (lt_of_lt_of_le hr_in h1)).mp h3⟩
      let Z_star : VecField4 := fun x => Z_rad (radOf (spatialProj4 x)) x
      -- On every sub-ball `euclidBall3 q₀ r` (`r ∈ Ico r_in s_star`), `Z_star = Z_rad r`.
      have hZ_star_eq : ∀ {r : ℝ} (hr : r ∈ Ico r_in s_star),
          ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r), Z_star x = Z_rad r x := by
        intro r hr x hx
        have hx_star : spatialProj4 x ∈ euclidBall3 q₀ s_star :=
          euclidBall3_mono q₀ (le_of_lt (lt_of_lt_of_le hr_in hr.1)) (le_of_lt hr.2) hx
        obtain ⟨hrad_Ico, hx_rad⟩ := hrad_mem hx_star
        dsimp only [Z_star]
        rcases le_total (radOf (spatialProj4 x)) r with hle | hle
        · exact hext_unique hrad_Ico.1 hle (le_trans (le_of_lt hr.2) hs_le_R)
            (hZ_rad_spec hrad_Ico) (hZ_rad_spec hr) x hx_rad
        · exact (hext_unique hr.1 hle (le_trans (le_of_lt hrad_Ico.2) hs_le_R)
            (hZ_rad_spec hr) (hZ_rad_spec hrad_Ico) x hx).symm
      refine ⟨⟨hs_ge_in, hs_le_R⟩, Z_star, ⟨fun μ => ?_, fun x hx a b => ?_⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
        obtain ⟨hrad_Ico, hx_rad⟩ := hrad_mem hx
        let U_loc : Set Vec4 := stationaryCylinder4 (euclidBall3 q₀ (radOf (spatialProj4 x)))
        have hU_loc_open : IsOpen U_loc := isOpen_stationaryCylinder4 (isOpen_euclidBall3 _ _)
        have hcd_loc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z_rad (radOf (spatialProj4 x)) y μ)
            (stationaryCylinder4 (euclidBall3 q₀ s_star) ∩ U_loc) :=
          ((hZ_rad_spec hrad_Ico).1.smooth μ).mono Set.inter_subset_right
        exact ⟨U_loc, hU_loc_open, hx_rad,
          hcd_loc.congr fun y hy => congr_fun (hZ_star_eq hrad_Ico y hy.2) μ⟩
      · obtain ⟨hrad_Ico, hx_rad⟩ := hrad_mem hx
        have hev : Z_star =ᶠ[nhds x] Z_rad (radOf (spatialProj4 x)) := by
          filter_upwards [(isOpen_stationaryCylinder4 (isOpen_euclidBall3 _ _)).mem_nhds hx_rad]
            with y hy
          exact hZ_star_eq hrad_Ico y hy
        have hlie_eq : lieDerivMetric4 Z_star S₀.g x a b =
            lieDerivMetric4 (Z_rad (radOf (spatialProj4 x))) S₀.g x a b := by
          unfold lieDerivMetric4
          have hp_eq : ∀ ρ σ : Fin 4,
              pderiv4 ρ (fun w => Z_star w σ) x =
                pderiv4 ρ (fun w => Z_rad (radOf (spatialProj4 x)) w σ) x :=
            fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
          simp_rw [hev.self_of_nhds, hp_eq]
        rw [hlie_eq]
        exact (hZ_rad_spec hrad_Ico).1.killing x hx_rad a b
      · obtain ⟨hrad_Ico, hx_rad⟩ := hrad_mem hx
        have hev : Z_star =ᶠ[nhds x] Z_rad (radOf (spatialProj4 x)) := by
          filter_upwards [(isOpen_stationaryCylinder4 (isOpen_euclidBall3 _ _)).mem_nhds hx_rad]
            with y hy
          exact hZ_star_eq hrad_Ico y hy
        ext μ
        unfold lieBracket4
        have hp_eq : ∀ ν : Fin 4,
            pderiv4 ν (fun w => Z_star w μ) x =
              pderiv4 ν (fun w => Z_rad (radOf (spatialProj4 x)) w μ) x :=
          fun ν => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) ν
        simp_rw [hev.self_of_nhds, hp_eq]
        exact congr_fun ((hZ_rad_spec hrad_Ico).2.1 x hx_rad) μ
      · have hr_mid : (r_in + s_star) / 2 ∈ Ico r_in s_star :=
          ⟨by linarith, by linarith⟩
        have hx_mid : x ∈ stationaryCylinder4 (euclidBall3 q₀ ((r_in + s_star) / 2)) :=
          euclidBall3_mono q₀ (le_of_lt hr_in) (le_of_lt (by linarith)) hx
        rw [hZ_star_eq hr_mid x hx_mid]
        exact (hZ_rad_spec hr_mid).2.2 x hx
  -- Step 2: Prove `s_star = R` by Carleman extension across `euclidSphere3 q₀ s_star` if `s_star < R`.
  obtain ⟨_, Z_star, hZ_star_k, hZ_star_c, hZ_star_a⟩ := hs_mem
  suffices hs_eq_R : s_star = R by
    rw [hs_eq_R] at hZ_star_k hZ_star_c
    exact ⟨Z_star, hZ_star_k, hZ_star_c, hZ_star_a⟩
  by_contra hne_R
  have hs_lt_R : s_star < R := lt_of_le_of_ne hs_le_R hne_R
  let W_amb : Set Vec3 := euclidBall3 q₀ R
  let W_orig : Set Vec3 := euclidBall3 q₀ s_star
  let C_slice : Set Vec3 := euclidSphere3 q₀ s_star
  have hW_amb_open : IsOpen W_amb := isOpen_euclidBall3 q₀ R
  have hW_orig_open : IsOpen W_orig := isOpen_euclidBall3 q₀ s_star
  have hW_orig_sub : W_orig ⊆ W_amb := euclidBall3_mono q₀ (le_of_lt hs_pos) (le_of_lt hs_lt_R)
  have hC_cpt : IsCompact C_slice := isCompact_euclidSphere3 q₀ (le_of_lt hs_pos)
  have hC_amb : C_slice ⊆ W_amb := fun q hq => by
    change euclidNormSq3 (q - q₀) < R ^ 2
    rw [hq]; nlinarith
  have hC_cl : C_slice ⊆ closure W_orig := euclidSphere3_subset_closure_euclidBall3 q₀ hs_pos
  have hW_amb_Ω : W_amb ⊆ S₀.Ω₃ := fun q hq => S₀.Q_sub_Ω₃ (hB_sub hq).1
  have hg_amb_vac : SatisfiesEinsteinVacuum4 S₀.g (stationaryCylinder4 W_amb) :=
    ⟨⟨isOpen_stationaryCylinder4 hW_amb_open,
      fun a b => (S₀.vacuum.smooth a b).mono fun _ hx => hW_amb_Ω hx,
      fun x hx => S₀.vacuum.lorentzian x (hW_amb_Ω hx)⟩,
     fun x hx a b => S₀.vacuum.ricci_zero x (hW_amb_Ω hx) a b⟩
  have hT_amb : IsKillingField4 stationaryVec4 S₀.g (stationaryCylinder4 W_amb) :=
    ⟨fun μ => (S₀.stationary_killing.smooth μ).mono fun _ hx => hW_amb_Ω hx,
     fun x hx a b => S₀.stationary_killing.killing x (hW_amb_Ω hx) a b⟩
  let f : Vec4 → ℝ := fun x => euclidNormSq3 (spatialProj4 x - q₀) - s_star ^ 2
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f euclidNormSq3
    refine (ContDiff.sum fun i _ => ?_).sub contDiff_const
    exact (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)).contDiff.sub contDiff_const).pow 2
  have hf_stat : ∀ x : Vec4, dirDeriv4 f x (stationaryVec4 x) = 0 := by
    intro x
    have hp0 : pderiv4 0 f x = 0 :=
      pderiv4_eq_zero_of_indep (hf_cd.differentiable (by simp) x) fun t => by
        dsimp [f]
        have : spatialProj4 (x + t • basisVec4 0) = spatialProj4 x := by
          ext i; simp [spatialProj4, basisVec4_apply]
        rw [this]
    unfold dirDeriv4 stationaryVec4
    simp only [basisVec4_apply, one_mul, zero_mul, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hp0]
  have hf_pderiv_succ : ∀ (i : Fin 3) (x : Vec4),
      pderiv4 i.succ f x = 2 * (spatialProj4 x i - q₀ i) := by
    intro i x
    apply pderiv4_eq_of_hasDerivAt (hf_cd.differentiable (by simp) x)
    have hfn : (fun t : ℝ => f (x + t • basisVec4 i.succ)) =
        fun t : ℝ => (∑ j : Fin 3,
          (spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0)) ^ 2) - s_star ^ 2 := by
      ext t
      dsimp only [f, euclidNormSq3, spatialProj4, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [basisVec4_apply, Fin.succ_inj]
      ring
    rw [hfn]
    have hd_sum : HasDerivAt
        (fun t : ℝ => ∑ j : Fin 3,
          (spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0)) ^ 2)
        (∑ j : Fin 3,
          2 * (spatialProj4 x j - q₀ j + 0 * (if j = i then (1 : ℝ) else 0)) *
            (if j = i then (1 : ℝ) else 0)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt
          (fun t : ℝ => spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0))
          (if j = i then (1 : ℝ) else 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add
          (spatialProj4 x j - q₀ j)
      have hmul := hlin.mul hlin
      convert hmul using 1
      · ext t; dsimp only [Pi.mul_apply]; ring
      · ring
    have hd := hd_sum.sub_const (s_star ^ 2)
    simpa [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] using hd
  -- Local Carleman extension at every `q ∈ C_slice = euclidSphere3 q₀ s_star`:
  have hloc_slice : ∀ q ∈ C_slice, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ W_amb ∧
      IsKillingField4 Z_q S₀.g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z_star x) := by
    intro q hq_C
    have hq_amb : q ∈ W_amb := hC_amb hq_C
    have hp0_amb : spacetimePoint4 0 q ∈ stationaryCylinder4 W_amb :=
      (mem_stationaryCylinder4_spacetimePoint4 W_amb 0 q).mpr hq_amb
    have hkn_neg : killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q) < 0 :=
      killingNorm_stationary_neg_on_outerTimelikeRegion3 S₀ (hB_sub hq_amb)
    have hdf_nz : ∃ α : Fin 4, pderiv4 α f (spacetimePoint4 0 q) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hdiff0 : ∀ i : Fin 3, q i - q₀ i = 0 := by
        intro i
        have h := hall0 i.succ
        rw [hf_pderiv_succ i (spacetimePoint4 0 q), spatialProj4_spacetimePoint4] at h
        linarith
      have hsq0 : euclidNormSq3 (q - q₀) = 0 := by
        unfold euclidNormSq3
        simp [Pi.sub_apply, hdiff0]
      have hsq_pos : 0 < s_star ^ 2 := sq_pos_of_pos hs_pos
      rw [← hq_C, hsq0] at hsq_pos
      exact lt_irrefl 0 hsq_pos
    have hconv : IsStrictlyTNullConvexAt4 S₀.g stationaryVec4 f (spacetimePoint4 0 q) :=
      vacuous_strict_T_null_convex_on_timelike4
        (hg_amb_vac.lorentzian _ hp0_amb) hkn_neg (hf_stat _) hdf_nz
    have hf_q0 : f (spacetimePoint4 0 q) = 0 := by
      dsimp [f]; rw [spatialProj4_spacetimePoint4, hq_C, sub_self]
    have hsub_neg : ∀ y ∈ W_amb, f (spacetimePoint4 0 y) < f (spacetimePoint4 0 q) → y ∈ W_orig := by
      intro y _ hy_lt
      rw [hf_q0] at hy_lt
      dsimp [f] at hy_lt
      rw [spatialProj4_spacetimePoint4] at hy_lt
      change euclidNormSq3 (y - q₀) < s_star ^ 2
      linarith
    obtain ⟨W_ext, Z_ext, hW_ext_open, hq_Wext, hW_ext_sub, hZ_ext_k, hZ_ext_t, _, hZ_ext_ag⟩ :=
      local_killing_extension_of_strict_T_null_convex
        hW_amb_open hW_amb_open hW_orig_open Subset.rfl hW_orig_sub
        hg_amb_vac hT_amb hq_amb hf_cd.contDiffOn (fun x _ => hf_stat x) hconv
        hsub_neg hZ_star_k hZ_star_c
    refine ⟨W_ext, Z_ext, hW_ext_open, hq_Wext, hW_ext_sub, hZ_ext_k, hZ_ext_t, ?_⟩
    intro x ⟨hx_Wext, hx_Worig⟩
    apply hZ_ext_ag x hx_Wext
    rw [hf_q0]
    dsimp [f]
    have hlt : euclidNormSq3 (spatialProj4 x - q₀) < s_star ^ 2 := hx_Worig
    linarith
  obtain ⟨V₀, Z_loc, hV₀_open, hC_V₀, hV₀_amb, hZ_loc_k, _, hZ_loc_c, hZ_loc_ag⟩ :=
    compact_slice_local_killing_gluing4
      hW_amb_open hW_orig_open hW_orig_sub hC_cpt hC_amb hC_cl
      hg_amb_vac.toIsSmoothLorentzianMetric4 hloc_slice
  -- Glue `Z_star` on `W_orig` and `Z_loc` on `V₀` to cover `W_new = W_orig ∪ V₀ ⊇ euclidClosedBall3 q₀ s_star`:
  let W_new : Set Vec3 := W_orig ∪ V₀
  have hW_new_open : IsOpen W_new := hW_orig_open.union hV₀_open
  let Z_new : VecField4 := fun x => if x ∈ stationaryCylinder4 W_orig then Z_star x else Z_loc x
  have hZ_new_orig : ∀ x ∈ stationaryCylinder4 W_orig, Z_new x = Z_star x :=
    fun x hx => by simp only [Z_new, hx, ↓reduceIte]
  have hZ_new_V₀ : ∀ x ∈ stationaryCylinder4 V₀, Z_new x = Z_loc x := by
    intro x hx
    by_cases hx_orig : x ∈ stationaryCylinder4 W_orig
    · simp only [Z_new, hx_orig, ↓reduceIte]
      exact (hZ_loc_ag x ⟨hx, hx_orig⟩).symm
    · simp only [Z_new, hx_orig, ↓reduceIte]
  have hZ_new_k : IsKillingField4 Z_new S₀.g (stationaryCylinder4 W_new) := by
    refine ⟨fun μ => contDiffOn_of_locally_contDiffOn fun x hx => ?_,
            fun x hx a b => ?_⟩
    · rcases hx with hx_o | hx_v
      · exact ⟨stationaryCylinder4 W_orig, isOpen_stationaryCylinder4 hW_orig_open, hx_o,
          ((hZ_star_k.smooth μ).mono Set.inter_subset_right).congr
            fun y hy => congr_fun (hZ_new_orig y hy.2) μ⟩
      · exact ⟨stationaryCylinder4 V₀, isOpen_stationaryCylinder4 hV₀_open, hx_v,
          ((hZ_loc_k.smooth μ).mono Set.inter_subset_right).congr
            fun y hy => congr_fun (hZ_new_V₀ y hy.2) μ⟩
    · rcases hx with hx_o | hx_v
      · have hev : Z_new =ᶠ[nhds x] Z_star := by
          filter_upwards [(isOpen_stationaryCylinder4 hW_orig_open).mem_nhds hx_o] with y hy
          exact hZ_new_orig y hy
        have hlie : lieDerivMetric4 Z_new S₀.g x a b = lieDerivMetric4 Z_star S₀.g x a b := by
          unfold lieDerivMetric4
          have hp : ∀ ρ σ : Fin 4, pderiv4 ρ (fun w => Z_new w σ) x = pderiv4 ρ (fun w => Z_star w σ) x :=
            fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
          simp_rw [hev.self_of_nhds, hp]
        rw [hlie]; exact hZ_star_k.killing x hx_o a b
      · have hev : Z_new =ᶠ[nhds x] Z_loc := by
          filter_upwards [(isOpen_stationaryCylinder4 hV₀_open).mem_nhds hx_v] with y hy
          exact hZ_new_V₀ y hy
        have hlie : lieDerivMetric4 Z_new S₀.g x a b = lieDerivMetric4 Z_loc S₀.g x a b := by
          unfold lieDerivMetric4
          have hp : ∀ ρ σ : Fin 4, pderiv4 ρ (fun w => Z_new w σ) x = pderiv4 ρ (fun w => Z_loc w σ) x :=
            fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
          simp_rw [hev.self_of_nhds, hp]
        rw [hlie]; exact hZ_loc_k.killing x hx_v a b
  have hZ_new_c : ∀ x ∈ stationaryCylinder4 W_new, lieBracket4 stationaryVec4 Z_new x = 0 := by
    intro x hx
    rcases hx with hx_o | hx_v
    · have hev : Z_new =ᶠ[nhds x] Z_star := by
        filter_upwards [(isOpen_stationaryCylinder4 hW_orig_open).mem_nhds hx_o] with y hy
        exact hZ_new_orig y hy
      ext μ; unfold lieBracket4
      have hp : ∀ ν : Fin 4, pderiv4 ν (fun w => Z_new w μ) x = pderiv4 ν (fun w => Z_star w μ) x :=
        fun ν => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) ν
      simp_rw [hev.self_of_nhds, hp]
      exact congr_fun (hZ_star_c x hx_o) μ
    · have hev : Z_new =ᶠ[nhds x] Z_loc := by
        filter_upwards [(isOpen_stationaryCylinder4 hV₀_open).mem_nhds hx_v] with y hy
        exact hZ_new_V₀ y hy
      ext μ; unfold lieBracket4
      have hp : ∀ ν : Fin 4, pderiv4 ν (fun w => Z_new w μ) x = pderiv4 ν (fun w => Z_loc w μ) x :=
        fun ν => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) ν
      simp_rw [hev.self_of_nhds, hp]
      exact congr_fun (hZ_loc_c x hx_v) μ
  -- Extract `r_next ∈ (s_star, R]` with `euclidBall3 q₀ r_next ⊆ W_new`:
  have hcb_new : euclidClosedBall3 q₀ s_star ⊆ W_new := by
    intro q hq
    have hle : euclidNormSq3 (q - q₀) ≤ s_star ^ 2 := hq
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (hC_V₀ heq)
  let r_mid : ℝ := (s_star + R) / 2
  have hrmid_gt : s_star < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < R := by dsimp [r_mid]; linarith
  let K_rem : Set Vec3 := euclidClosedBall3 q₀ r_mid \ W_new
  have hK_rem_cpt : IsCompact K_rem :=
    (isCompact_euclidClosedBall3 q₀ (le_of_lt (lt_trans hs_pos hrmid_gt))).diff hW_new_open
  obtain ⟨r_next, hr_next_gt, hr_next_le, hB_next_sub⟩ :
      ∃ r_next : ℝ, s_star < r_next ∧ r_next ≤ R ∧ euclidBall3 q₀ r_next ⊆ W_new := by
    by_cases hne : K_rem.Nonempty
    · obtain ⟨q_m, hq_m, hmin⟩ := hK_rem_cpt.exists_isMinOn hne
        ((continuous_euclidNormSq3.comp (continuous_id.sub continuous_const)).continuousOn)
      have hgt_sq : s_star ^ 2 < euclidNormSq3 (q_m - q₀) := by
        by_contra hle
        exact hq_m.2 (hcb_new (not_lt.mp hle))
      let r_n : ℝ := min r_mid (Real.sqrt (euclidNormSq3 (q_m - q₀)))
      have hsqrt_gt : s_star < Real.sqrt (euclidNormSq3 (q_m - q₀)) := by
        rw [← Real.sqrt_sq (le_of_lt hs_pos)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt_sq
      have hrn_gt : s_star < r_n := lt_min hrmid_gt hsqrt_gt
      have hrn_le : r_n ≤ R := le_trans (min_le_left _ _) (le_of_lt hrmid_lt)
      refine ⟨r_n, hrn_gt, hrn_le, fun q hq => ?_⟩
      by_contra hnotW
      have hq_cb : q ∈ euclidClosedBall3 q₀ r_mid := by
        change euclidNormSq3 (q - q₀) ≤ r_mid ^ 2
        have hlt : euclidNormSq3 (q - q₀) < r_n ^ 2 := hq
        have hle : r_n ≤ r_mid := min_le_left _ _
        have hrn_pos : 0 < r_n := lt_trans hs_pos hrn_gt
        nlinarith
      have hge : euclidNormSq3 (q_m - q₀) ≤ euclidNormSq3 (q - q₀) := hmin ⟨hq_cb, hnotW⟩
      have hle_rn : r_n ≤ Real.sqrt (euclidNormSq3 (q_m - q₀)) := min_le_right _ _
      have hrn_pos : 0 < r_n := lt_trans hs_pos hrn_gt
      have hsq_le : r_n ^ 2 ≤ euclidNormSq3 (q_m - q₀) := by
        have h1 : r_n ^ 2 ≤ (Real.sqrt (euclidNormSq3 (q_m - q₀))) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (euclidNormSq3_nonneg _)] at h1
      have hlt : euclidNormSq3 (q - q₀) < r_n ^ 2 := hq
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨r_mid, hrmid_gt, le_of_lt hrmid_lt, fun q hq => ?_⟩
      by_contra hnotW
      have hlt : euclidNormSq3 (q - q₀) < r_mid ^ 2 := hq
      have hmem : q ∈ K_rem := ⟨le_of_lt hlt, hnotW⟩
      rw [hne] at hmem; exact hmem
  have hr_next_mem : r_next ∈ I_reach := by
    have hsub : stationaryCylinder4 (euclidBall3 q₀ r_next) ⊆ stationaryCylinder4 W_new :=
      fun _ hx => hB_next_sub hx
    have hsub_in : stationaryCylinder4 (euclidBall3 q₀ r_in) ⊆ stationaryCylinder4 W_orig :=
      fun _ hx => euclidBall3_mono q₀ (le_of_lt hr_in) hs_ge_in hx
    refine ⟨⟨le_trans hs_ge_in (le_of_lt hr_next_gt), hr_next_le⟩, Z_new,
      ⟨fun μ => (hZ_new_k.smooth μ).mono hsub,
       fun x hx a b => hZ_new_k.killing x (hsub hx) a b⟩,
      fun x hx => hZ_new_c x (hsub hx),
      fun x hx => (hZ_new_orig x (hsub_in hx)).trans (hZ_star_a x hx)⟩
  have : r_next ≤ s_star := le_csSup hI_bdd hr_next_mem
  linarith

/-- Arbitrary-subball `[T, Z] = 0` Killing extension on `euclidBall3 q₀ R₀` whenever
`euclidBall3 q₀ (3 R₀) ⊆ outerTimelikeRegion3 S₀`. -/
theorem timelike_local_killing_ball_extension4
    (S₀ : RotatingDegenerateVacuumExterior4)
    {q₀ : Vec3} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hB3_sub : euclidBall3 q₀ (3 * R₀) ⊆ outerTimelikeRegion3 S₀)
    {q₁ : Vec3} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hsub₁ : euclidBall3 q₁ r₁ ⊆ euclidBall3 q₀ R₀)
    {Z_in : VecField4}
    (hZ_kill : IsKillingField4 Z_in S₀.g (stationaryCylinder4 (euclidBall3 q₁ r₁)))
    (hZ_comm : ∀ x ∈ stationaryCylinder4 (euclidBall3 q₁ r₁),
      lieBracket4 stationaryVec4 Z_in x = 0) :
    ∃ Z_out : VecField4,
      IsKillingField4 Z_out S₀.g (stationaryCylinder4 (euclidBall3 q₀ R₀)) ∧
      (∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ R₀),
        lieBracket4 stationaryVec4 Z_out x = 0) ∧
      (∀ x ∈ stationaryCylinder4 (euclidBall3 q₁ r₁), Z_out x = Z_in x) := by
  have hq₁_in : q₁ ∈ euclidBall3 q₀ R₀ := hsub₁ (mem_euclidBall3_self q₁ hr₁)
  obtain ⟨h0_sub_2, h2_sub_3⟩ := euclidBall3_double_triple_inclusion hR₀ hq₁_in
  let r_sub : ℝ := min r₁ R₀
  have hr_sub_pos : 0 < r_sub := lt_min hr₁ hR₀
  have hr_sub_le_2R : r_sub ≤ 2 * R₀ := le_trans (min_le_right _ _) (by linarith)
  have hB_sub_r₁ : stationaryCylinder4 (euclidBall3 q₁ r_sub) ⊆
      stationaryCylinder4 (euclidBall3 q₁ r₁) :=
    fun _ hx => euclidBall3_mono q₁ (le_of_lt hr_sub_pos) (min_le_left _ _) hx
  obtain ⟨Z_2R, hZ_2R_k, hZ_2R_c, hZ_2R_ag⟩ :=
    timelike_concentric_ball_killing_extension4 S₀ hr_sub_pos hr_sub_le_2R
      (h2_sub_3.trans hB3_sub)
      ⟨fun μ => (hZ_kill.smooth μ).mono hB_sub_r₁,
       fun x hx a b => hZ_kill.killing x (hB_sub_r₁ hx) a b⟩
      (fun x hx => hZ_comm x (hB_sub_r₁ hx))
  have hcyl_0_2 : stationaryCylinder4 (euclidBall3 q₀ R₀) ⊆
      stationaryCylinder4 (euclidBall3 q₁ (2 * R₀)) :=
    fun _ hx => h0_sub_2 hx
  have hcyl_1_2 : stationaryCylinder4 (euclidBall3 q₁ r₁) ⊆
      stationaryCylinder4 (euclidBall3 q₁ (2 * R₀)) :=
    fun _ hx => h0_sub_2 (hsub₁ hx)
  have hB1_Ω : euclidBall3 q₁ r₁ ⊆ S₀.Ω₃ :=
    fun q hq => S₀.Q_sub_Ω₃ (hB3_sub (h2_sub_3 (h0_sub_2 (hsub₁ hq)))).1
  have hagree_full : ∀ x ∈ stationaryCylinder4 (euclidBall3 q₁ r₁), Z_2R x = Z_in x :=
    killing_eq_on_connected_cyl_of_agree_on_open4 S₀
      (isOpen_euclidBall3 q₁ r₁) (isConnected_euclidBall3 q₁ hr₁) hB1_Ω
      (isOpen_euclidBall3 q₁ r_sub) ⟨q₁, mem_euclidBall3_self q₁ hr_sub_pos⟩
      (euclidBall3_mono q₁ (le_of_lt hr_sub_pos) (min_le_left _ _))
      ⟨fun μ => (hZ_2R_k.smooth μ).mono hcyl_1_2,
       fun x hx a b => hZ_2R_k.killing x (hcyl_1_2 hx) a b⟩
      hZ_kill hZ_2R_ag
  exact ⟨Z_2R,
    ⟨fun μ => (hZ_2R_k.smooth μ).mono hcyl_0_2,
     fun x hx a b => hZ_2R_k.killing x (hcyl_0_2 hx) a b⟩,
    fun x hx => hZ_2R_c x (hcyl_0_2 hx), hagree_full⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
