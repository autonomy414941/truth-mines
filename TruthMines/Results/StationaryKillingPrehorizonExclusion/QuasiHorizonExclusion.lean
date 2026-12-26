/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Connected.PathConnected
public import TruthMines.Core.Analysis.ODE.LocalFlow
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.DistanceOrder
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import Mathlib.Tactic.FinCases
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.KillingWaveTransport
public import TruthMines.Results.StationaryKillingPrehorizonExclusion.CoreCausalityBridge

/-!
# Coordinate Null-Screen Vacuum Trace and Asymptotic-Sphere Flight-Time Second-Variation Exclusion

Formalizes:
1. **Quasi-Horizon Definitions, Coordinate Geodesic Bridge, and Vacuum Null-Screen Trace**:
   defines `IsMaximalNullGeneratorIn4` and `IsCompactInvariantQuasiHorizon3`, translates
   `TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.IsGeodesicOn` on
   `OpenSpacetime4 E hE` to the coordinate `christoffel4` geodesic ODE (`coreGeodesicOn_christoffel_ode4`),
   constructs parallel-transported 2D transverse orthonormal screens along null geodesics, and
   proves exact 2-screen Riemann trace cancellation `∑_{a=1}^2 R(e_a, γ', e_a, γ') = 0` from
   `Ric(g) = 0` (`vacuum_null_screen_riemann_trace_zero4`).
2. **Asymptotic End Null-Ray Bounds and Sphere Flight-Time Second-Variation Contradiction**:
   analyzes the `O₂(r⁻¹)` outer end metric `g_end`, parallel transport and two-parameter energy
   second variation along null geodesics (`two_param_energy_derivs_at_zero4`), and proves that no
   null geodesic in `S.exteriorDomain` between two points on a large asymptotic coordinate sphere
   `S²_R` (`R ≥ S.asympRadius`) passing through an interior compact region can minimize stationary
   coordinate flight time (`no_sphere_flight_time_minimizing_null_geodesic`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Filter Finset Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion

lemma contDiff_spatialProj4_e4 : ContDiff ℝ (⊤ : ℕ∞) spatialProj4 := by
  have hfn : spatialProj4 = fun x : Vec4 =>
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i : Fin 3 => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ) x) := by
    funext x; rfl
  rw [hfn]
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.contDiff.comp
    (contDiff_pi.mpr fun i => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff)

lemma continuous_spatialProj4_e4 : Continuous spatialProj4 :=
  contDiff_spatialProj4_e4.continuous

lemma contDiff_spacetimePoint4_e4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) := by
  have hfn : (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) =
      fun p : ℝ × Vec3 =>
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cases p.1 fun i : Fin 3 => (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) p.2) := by
    funext p; rfl
  rw [hfn]
  refine (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.symm.contDiff.comp (contDiff_pi.mpr fun μ => ?_)
  cases μ using Fin.cases with
  | zero => exact contDiff_fst
  | succ i => exact (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd

lemma continuous_spacetimePoint4_e4 :
    Continuous (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) :=
  contDiff_spacetimePoint4_e4.continuous

@[simp]
lemma spatialProj4_spacetimePoint4_e4 (t : ℝ) (q : Vec3) :
    spatialProj4 (spacetimePoint4 t q) = q := by
  ext i; simp [spatialProj4, spacetimePoint4]

@[simp]
lemma spacetimePoint4_zero_coord_e4 (t : ℝ) (q : Vec3) :
    spacetimePoint4 t q 0 = t := rfl

@[simp]
lemma spacetimePoint4_succ_coord_e4 (t : ℝ) (q : Vec3) (i : Fin 3) :
    spacetimePoint4 t q i.succ = q i := rfl

lemma spacetimePoint4_spatialProj4_e4 (x : Vec4) :
    spacetimePoint4 (x 0) (spatialProj4 x) = x := by
  ext μ; cases μ using Fin.cases <;> rfl

lemma stationaryFlow4_spacetimePoint4_e4 (s t : ℝ) (q : Vec3) :
    stationaryFlow4 s (spacetimePoint4 t q) = spacetimePoint4 (t + s) q := by
  ext μ
  cases μ using Fin.cases with
  | zero =>
    change t + s * (basisVec4 0) 0 = t + s
    have : (basisVec4 0 : Vec4) 0 = 1 := by
      change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1; simp
    rw [this, mul_one]
  | succ i =>
    change q i + s * (basisVec4 0) i.succ = q i
    have : (basisVec4 0 : Vec4) i.succ = 0 := by
      change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0; simp
    rw [this, mul_zero, add_zero]

@[simp]
lemma spatialProj4_stationaryFlow4_e4 (s : ℝ) (x : Vec4) :
    spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
  conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x, stationaryFlow4_spacetimePoint4_e4,
    spatialProj4_spacetimePoint4_e4]

lemma isOpen_stationaryCylinder4_e4 {W : Set Vec3} (hW : IsOpen W) :
    IsOpen (stationaryCylinder4 W) :=
  hW.preimage continuous_spatialProj4_e4

lemma isOpen_of_isOpen_stationaryCylinder4_e4 {W : Set Vec3}
    (h : IsOpen (stationaryCylinder4 W)) : IsOpen W := by
  have hpre : W = (fun q : Vec3 => spacetimePoint4 0 q) ⁻¹' stationaryCylinder4 W := by
    ext q; simp [stationaryCylinder4]
  rw [hpre]
  exact h.preimage (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id))

lemma isConnected_stationaryCylinder4_e4 {W : Set Vec3} (hW : IsConnected W) :
    IsConnected (stationaryCylinder4 W) := by
  have himg : stationaryCylinder4 W =
      (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) '' (Set.univ ×ˢ W) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x 0, spatialProj4 x), ⟨trivial, hx⟩, spacetimePoint4_spatialProj4_e4 x⟩
    · rintro ⟨⟨t, q⟩, ⟨_, hq⟩, rfl⟩
      simpa [stationaryCylinder4] using hq
  rw [himg]
  exact (isConnected_univ.prod hW).image _ continuous_spacetimePoint4_e4.continuousOn

lemma isOpen_exteriorBall3_e3 (R : ℝ) : IsOpen (exteriorBall3 R) :=
  isOpen_lt continuous_const continuous_norm

lemma isCompact_closedShell3_e3 (r₁ r₂ : ℝ) :
    IsCompact {u : Vec3 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ r₂} := by
  have hsub : {u : Vec3 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ r₂} =
      Metric.closedBall (0 : Vec3) r₂ ∩ {u : Vec3 | r₁ ≤ ‖u‖} := by
    ext u
    simp [Metric.mem_closedBall, dist_zero_right, and_comm]
  rw [hsub]
  exact (isCompact_closedBall (0 : Vec3) r₂).inter_right (isClosed_le continuous_const continuous_norm)

lemma spacelike_of_lorentzian_orth_timelike_ci
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hlor : IsLorentzianMatrix4 M)
    {N v : Vec4} (hN : quadForm4 M N < 0)
    (horth : bilinForm4 M N v = 0) (hv : v ≠ 0) :
    0 < quadForm4 M v := by
  rcases hlor.spacelike3_exists with ⟨e₁, e₂, e₃, hsp3⟩
  let E : Matrix (Fin 4) (Fin 4) ℝ := fun μ a =>
    match a with
    | ⟨0, _⟩ => e₁ μ
    | ⟨1, _⟩ => e₂ μ
    | ⟨2, _⟩ => e₃ μ
    | ⟨3, _⟩ => N μ
  have hE_inj : Function.Injective E.mulVec := by
    intro c₁ c₂ hEq
    have h0 : E.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    let c : Fin 4 → ℝ := c₁ - c₂
    let u_s : Vec4 := c 0 • e₁ + c 1 • e₂ + c 2 • e₃
    have hu_eq : u_s = (-c 3) • N := by
      ext μ
      have hμ := congr_fun h0 μ
      simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hμ
      change c 0 * e₁ μ + c 1 * e₂ μ + c 2 * e₃ μ = (-c 3) * N μ
      dsimp [c] at hμ ⊢
      linarith
    have hqu : quadForm4 M u_s = (c 3) ^ 2 * quadForm4 M N := by
      rw [hu_eq]
      unfold quadForm4 bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have hu_nn : 0 ≤ quadForm4 M u_s := by
      by_cases hcz : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0
      · have hus0 : u_s = 0 := by simp [u_s, hcz.1, hcz.2.1, hcz.2.2]
        rw [hus0]; unfold quadForm4 bilinForm4; simp
      · push Not at hcz
        have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
          by_cases h0' : c 0 = 0
          · by_cases h1' : c 1 = 0
            · exact Or.inr (Or.inr (hcz h0' h1'))
            · exact Or.inr (Or.inl h1')
          · exact Or.inl h0'
        exact le_of_lt (hsp3 (c 0) (c 1) (c 2) hor)
    have hc3 : c 3 = 0 := by
      by_contra hc3_ne
      have hneg : (c 3) ^ 2 * quadForm4 M N < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc3_ne) hN
      linarith
    have hus_q0 : quadForm4 M u_s = 0 := by rw [hqu, hc3]; ring
    have hcz : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      by_contra hnot
      push Not at hnot
      have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
        by_cases h0' : c 0 = 0
        · by_cases h1' : c 1 = 0
          · exact Or.inr (Or.inr (hnot h0' h1'))
          · exact Or.inr (Or.inl h1')
        · exact Or.inl h0'
      linarith [hsp3 (c 0) (c 1) (c 2) hor]
    ext a
    have hca : c a = 0 := by
      fin_cases a
      · exact hcz.1
      · exact hcz.2.1
      · exact hcz.2.2
      · exact hc3
    dsimp [c] at hca
    linarith
  have hE_unit : IsUnit E.det :=
    (Matrix.isUnit_iff_isUnit_det E).mp (Matrix.mulVec_injective_iff_isUnit.mp hE_inj)
  let c : Fin 4 → ℝ := E⁻¹.mulVec (fun μ => v μ)
  have hEc : E.mulVec c = fun μ => v μ := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E hE_unit, Matrix.one_mulVec]
  let u : Vec4 := c 0 • e₁ + c 1 • e₂ + c 2 • e₃
  have hu_v : u = v - c 3 • N := by
    ext μ
    have hμ := congr_fun hEc μ
    simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hμ
    change c 0 * e₁ μ + c 1 * e₂ μ + c 2 * e₃ μ = v μ - c 3 * N μ
    linarith
  have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hu0 : u = 0 := by simp [u, hnot.1, hnot.2.1, hnot.2.2]
    have hv_eq : v = c 3 • N := by
      ext μ
      have := congr_arg (fun w : Vec4 => w μ) (hu0.symm.trans hu_v)
      change 0 = v μ - c 3 * N μ at this
      change v μ = c 3 * N μ
      linarith
    have hpair : bilinForm4 M N v = c 3 * quadForm4 M N := by
      rw [hv_eq]
      unfold quadForm4 bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [horth] at hpair
    have hc3 : c 3 = 0 := by nlinarith [hN, hpair]
    rw [hc3, zero_smul] at hv_eq
    exact hv hv_eq
  have hu_pos : 0 < quadForm4 M u := hsp3 (c 0) (c 1) (c 2) hor
  have hMs : ∀ a b : Fin 4, M b a = M a b := fun a b => by
    have := congr_fun (congr_fun hlor.isSymm a) b
    simpa [Matrix.transpose_apply] using this
  have hexp : quadForm4 M (v - c 3 • N) =
      quadForm4 M v - 2 * c 3 * bilinForm4 M N v + (c 3) ^ 2 * quadForm4 M N := by
    unfold quadForm4 bilinForm4
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    simp_rw [hMs 0 1, hMs 0 2, hMs 0 3, hMs 1 2, hMs 1 3, hMs 2 3]
    ring
  rw [hu_v, hexp, horth, mul_zero, sub_zero] at hu_pos
  have hle : (c 3) ^ 2 * quadForm4 M N ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hN.le
  linarith


lemma contDiffOn_riemann4_qh {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0) (σ ρ μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann4 g x σ ρ μ ν) U := by
  have hΓ := fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hpΓ : ∀ c s a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => pderiv4 c (fun z => christoffel4 g z s a b) x) U := by
    intro c s a b
    unfold pderiv4
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 c)).contDiff.comp_contDiffOn
      ((hΓ s a b).fderiv_of_isOpen hOpen (by simp))
  unfold riemann4 TruthMines.Core.Geometry.Lorentzian.Coordinate.riemann
  refine ((hpΓ μ σ ν ρ).sub (hpΓ ν σ μ ρ)).add (ContDiffOn.sum fun lam _ => ?_)
  exact ((hΓ σ μ lam).mul (hΓ lam ν ρ)).sub ((hΓ σ ν lam).mul (hΓ lam μ ρ))

namespace SmoothStationaryVacuumDOC4

variable (S : SmoothStationaryVacuumDOC4)

lemma isOpen_exteriorDomain : IsOpen S.exteriorDomain :=
  isOpen_stationaryCylinder4_e4 S.Q_open

lemma pderiv4_zero_metric {x : Vec4} (hx : x ∈ S.exteriorDomain) (μ ν : Fin 4) :
    pderiv4 0 (fun z => S.g z μ ν) x = 0 := by
  have hk := S.killing_T x hx μ ν
  unfold lieDerivMetric4 at hk
  have hp : ∀ α σ : Fin 4, pderiv4 α (fun z : Vec4 => stationaryVec4 z σ) x = 0 :=
    fun _ _ => by unfold pderiv4 stationaryVec4; simp
  have hb0 : ∀ σ : Fin 4, stationaryVec4 x σ = if σ = 0 then 1 else 0 := by
    intro σ
    change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) σ = _
    simp [Pi.single_apply]
  simp only [hp, mul_zero, add_zero, hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, one_mul, zero_mul] at hk
  linarith

lemma g_spacetimePoint4_eq {q : Vec3} (hq : q ∈ S.Q) (t : ℝ) :
    S.g (spacetimePoint4 t q) = S.g (spacetimePoint4 0 q) := by
  ext μ ν
  let φ : ℝ → ℝ := fun s => S.g (spacetimePoint4 s q) μ ν
  have hderiv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hxs : spacetimePoint4 s q ∈ S.exteriorDomain := by
      simpa [SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq
    have hg_diff : DifferentiableAt ℝ (fun z => S.g z μ ν) (spacetimePoint4 s q) :=
      (((S.vacuum.smooth μ ν).contDiffAt
        (S.vacuum.isOpen_domain.mem_nhds hxs)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hline : HasDerivAt (fun u : ℝ => spacetimePoint4 u q) (basisVec4 0) s := by
      have hfn : (fun u : ℝ => spacetimePoint4 u q) =
          fun u : ℝ => spacetimePoint4 0 q + u • basisVec4 0 := by
        funext u
        rw [← stationaryFlow4, stationaryFlow4_spacetimePoint4_e4, zero_add]
      rw [hfn]
      simpa using ((hasDerivAt_id s).smul_const (basisVec4 0)).const_add (spacetimePoint4 0 q)
    have hcomp := hg_diff.hasFDerivAt.comp_hasDerivAt s hline
    change HasDerivAt φ (pderiv4 0 (fun z => S.g z μ ν) (spacetimePoint4 s q)) s at hcomp
    rwa [S.pderiv4_zero_metric hxs μ ν] at hcomp
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

lemma killingNorm_stationary_eq_g00 (x : Vec4) :
    killingNorm4 stationaryVec4 S.g x = S.g x 0 0 := by
  unfold killingNorm4 quadForm4 bilinForm4
  have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 := by
    intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
  simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

lemma killingNorm_stationary_spacetimePoint4_eq {q : Vec3} (hq : q ∈ S.Q) (t : ℝ) :
    killingNorm4 stationaryVec4 S.g (spacetimePoint4 t q) =
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) := by
  rw [S.killingNorm_stationary_eq_g00, S.killingNorm_stationary_eq_g00,
      S.g_spacetimePoint4_eq hq t]

end SmoothStationaryVacuumDOC4


/-! ### 1. Quasi-Horizon Definitions, Coordinate Geodesic Bridge, and Vacuum Null-Screen Trace -/

/-- A smooth affine null geodesic `β : I → E` defined on an open interval `I ⊆ ℝ` containing `0`
that is maximally extended inside `E` (cannot tend to any limit in `E` at a frontier point of `I`). -/
structure IsMaximalNullGeneratorIn4
    (g : Sym2Field4) (E : Set Vec4) (I : Set ℝ) (β : ℝ → Vec4) : Prop where
  isOpen_I : IsOpen I
  convex_I : Convex ℝ I
  zero_mem_I : (0 : ℝ) ∈ I
  maps_E : MapsTo β I E
  smooth_β : ContDiffOn ℝ (⊤ : ℕ∞) β I
  deriv_zero_ne : deriv β 0 ≠ 0
  null_tangent : ∀ s ∈ I, quadForm4 (g (β s)) (deriv β s) = 0
  geodesic_ode :
    ∀ s ∈ I, ∀ σ : Fin 4,
      HasDerivAt (fun u => deriv β u σ)
        (-∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (β s) σ α ν * deriv β s α * deriv β s ν) s
  no_frontier_limit_in_E :
    ∀ s_lim ∈ frontier I,
      ¬ ∃ x_lim ∈ E, Tendsto β (nhdsWithin s_lim I) (nhds x_lim)

/-- Relatively closed `T`-invariant null quasi-horizon `K₀ ⊆ S.Q`
(Chruściel–Galloway `arXiv:1004.0513v1`, Definition 2.3): `K₀` is a nonempty subset of `S.Q`
that is relatively closed in `S.Q` (`K₀_closed_in_Q`; compactness of the restricted effective locus
`K_eff` inside a bounded spatial region is established in `ClosedQuasiHorizonExclusion.lean`) such
that through every `q_* ∈ K₀` passes a local smooth spatial leaf `{q ∈ V_q | ψ q = 0} ⊆ K₀`
whose stationary lift `ℝ × {ψ = 0}` is null at `(0, q_*)` and admits a maximally extended null
geodesic generator `β : I → E` through `(0, q_*)` tangent to `ℝ × {ψ = 0}` whose spatial projection
remains in `K₀` for all `s ∈ I`. -/
structure IsClosedInvariantQuasiHorizon3
    (S : SmoothStationaryVacuumDOC4) (K₀ : Set Vec3) : Prop where
  K₀_closed_in_Q : ∀ q ∈ S.Q, q ∈ closure K₀ → q ∈ K₀
  K₀_nonempty : K₀.Nonempty
  K₀_sub_Q : K₀ ⊆ S.Q
  local_leaf_and_generator :
    ∀ q_star ∈ K₀,
      ∃ (V_q : Set Vec3) (ψ : Vec3 → ℝ) (I : Set ℝ) (β : ℝ → Vec4),
        IsOpen V_q ∧ q_star ∈ V_q ∧ V_q ⊆ S.Q ∧
        ContDiffOn ℝ (⊤ : ℕ∞) ψ V_q ∧
        ψ q_star = 0 ∧
        (∃ i : Fin 3, fderiv ℝ ψ q_star (EuclideanSpace.single i (1 : ℝ)) ≠ 0) ∧
        (∀ q ∈ V_q, ψ q = 0 → q ∈ K₀) ∧
        gradNormSq4 S.g (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star) = 0 ∧
        IsMaximalNullGeneratorIn4 S.g S.exteriorDomain I β ∧
        β 0 = spacetimePoint4 0 q_star ∧
        dirDeriv4 (fun x => ψ (spatialProj4 x)) (spacetimePoint4 0 q_star) (deriv β 0) = 0 ∧
        (∀ s ∈ I, spatialProj4 (β s) ∈ K₀)

lemma basisVec4_coord_ite (ρ ν : Fin 4) :
    basisVec4 ρ ν = if ν = ρ then (1 : ℝ) else 0 := by
  change (Pi.single ρ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = ρ then 1 else 0
  simp [Pi.single_apply]

lemma bilinForm4_add_left_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Vec4) :
    bilinForm4 M (u₁ + u₂) v = bilinForm4 M u₁ v + bilinForm4 M u₂ v := by
  unfold bilinForm4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * (u₁ μ + u₂ μ) * v ν = M μ ν * u₁ μ * v ν + M μ ν * u₂ μ * v ν
  ring

lemma bilinForm4_sub_left_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Vec4) :
    bilinForm4 M (u₁ - u₂) v = bilinForm4 M u₁ v - bilinForm4 M u₂ v := by
  unfold bilinForm4
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * (u₁ μ - u₂ μ) * v ν = M μ ν * u₁ μ * v ν - M μ ν * u₂ μ * v ν
  ring

lemma bilinForm4_smul_left_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) (u v : Vec4) :
    bilinForm4 M (a • u) v = a * bilinForm4 M u v := by
  unfold bilinForm4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * (a * u μ) * v ν = a * (M μ ν * u μ * v ν)
  ring

lemma bilinForm4_add_right_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (u v₁ v₂ : Vec4) :
    bilinForm4 M u (v₁ + v₂) = bilinForm4 M u v₁ + bilinForm4 M u v₂ := by
  unfold bilinForm4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * u μ * (v₁ ν + v₂ ν) = M μ ν * u μ * v₁ ν + M μ ν * u μ * v₂ ν
  ring

lemma bilinForm4_smul_right_qh (M : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) (u v : Vec4) :
    bilinForm4 M u (a • v) = a * bilinForm4 M u v := by
  unfold bilinForm4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  change M μ ν * u μ * (a * v ν) = a * (M μ ν * u μ * v ν)
  ring

lemma openSpacetime4_mvfderiv_chartAt_eq {E : Set Vec4} (hE : IsOpen E)
    (p₀ p : OpenSpacetime4 E hE) (v : TangentSpace 𝓘(ℝ, Vec4) p) :
    mvfderiv 𝓘(ℝ, Vec4) (chartAt Vec4 p₀) p v = (v : Vec4) := by
  classical
  let U := OpenSpacetime4 E hE
  let c := chartAt Vec4 p₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas p₀
  have hp : p ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  have hmd : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p :=
    (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
  change (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p v : Vec4) = (v : Vec4)
  simp only [mfderiv, hmd, ↓reduceIte]
  rw [writtenInExtChartAt, show range (𝓘(ℝ, Vec4) : Vec4 → Vec4) = univ by simp, fderivWithin_univ]
  have hp_eq : (extChartAt 𝓘(ℝ, Vec4) p) p = p.1 := by
    simp [extChartAt, TopologicalSpace.Opens.chartAt_eq]
  rw [hp_eq]
  have hev : ((extChartAt 𝓘(ℝ, Vec4) (c p)) ∘ c ∘ (extChartAt 𝓘(ℝ, Vec4) p).symm) =ᶠ[𝓝 p.1]
      (fun y : Vec4 => y) := by
    filter_upwards [hE.mem_nhds p.2] with y hy
    let yU : U := ⟨y, hy⟩
    have hy_src : yU ∈ (chartAt Vec4 p).source := by
      simp [TopologicalSpace.Opens.chartAt_eq]
    have hy_eq : (chartAt Vec4 p) yU = y := by
      simp [TopologicalSpace.Opens.chartAt_eq]; rfl
    dsimp [Function.comp, extChartAt]
    rw [← hy_eq, (chartAt Vec4 p).left_inv hy_src]
    simp [c, TopologicalSpace.Opens.chartAt_eq]
  rw [hev.fderiv_eq, fderiv_fun_id]
  rfl

lemma openSpacetime4_atlasField_eq {E : Set Vec4} (hE : IsOpen E)
    (p₀ p : OpenSpacetime4 E hE) (u : Vec4) :
    (AtlasChart.field (chartAt Vec4 p₀) u p : Vec4) = u := by
  let U := OpenSpacetime4 E hE
  let c := chartAt Vec4 p₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas p₀
  have hp : p ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  have hpush : mvfderiv 𝓘(ℝ, Vec4) c p (AtlasChart.field c u p) = u :=
    AtlasChart.push_field c hc u hp
  rwa [openSpacetime4_mvfderiv_chartAt_eq hE p₀ p (AtlasChart.field c u p)] at hpush

/-- Coordinate identification of `AtlasChart.connectionSymbol` on `OpenSpacetime4 E hE` with
`christoffel4` for any compatible torsion-free connection `D`. -/
lemma openSpacetime4_connectionSymbol_eq_christoffel4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : OpenSpacetime4 E hE → Type _)}
    (hmet : (coreLorentzianMetric4 hE hg_sm hg_lor).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    (b : Module.Basis (Fin 4) ℝ Vec4)
    (p : OpenSpacetime4 E hE) (u v : Vec4) (σ : Fin 4) :
    AtlasChart.connectionSymbol b (chartAt Vec4 p) D p u v σ =
      ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g p.1 σ α ν * u α * v ν := by
  let U := OpenSpacetime4 E hE
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  let Z_vec : Vec4 := AtlasChart.connectionSymbol b c D p u v
  have hZ_eq : Z_vec = (D (AtlasChart.field c u) p (AtlasChart.field c v p) : Vec4) := by
    have h1 := AtlasChart.connectionSymbol_apply b c hc D hp u v
    exact h1.trans (openSpacetime4_mvfderiv_chartAt_eq hE p p
      (D (AtlasChart.field c u) p (AtlasChart.field c v p)))
  have hrate : ∀ (a d e : Vec4),
      G.toPseudoRiemannianMetric.metricRate
        (AtlasChart.field c a) (AtlasChart.field c d) (AtlasChart.field c e) p =
      ∑ μ : Fin 4, a μ * ∑ α : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun z => g z α ν) p.1 * d α * e ν := by
    intro a d e
    unfold PseudoRiemannianMetric.metricRate
    rw [AtlasChart.rate c hc hp (G.toPseudoRiemannianMetric.pairField
      (AtlasChart.field c d) (AtlasChart.field c e)) a]
    have hcp : c p = p.1 := by simp [c, TopologicalSpace.Opens.chartAt_eq]
    rw [hcp]
    have hev : (fun y : Vec4 =>
        G.toPseudoRiemannianMetric.pairField
          (AtlasChart.field c d) (AtlasChart.field c e) (c.symm y)) =ᶠ[𝓝 p.1]
        (fun y : Vec4 => bilinForm4 (g y) d e) := by
      filter_upwards [hE.mem_nhds p.2] with y hy
      let yU : U := ⟨y, hy⟩
      have hyU_src : yU ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
      have hcyU : c yU = y := by simp [c, TopologicalSpace.Opens.chartAt_eq]; rfl
      have hsymm_y : c.symm y = yU := by
        rw [← hcyU]
        exact c.left_inv hyU_src
      rw [hsymm_y]
      unfold PseudoRiemannianMetric.pairField
      rw [openSpacetime4_atlasField_eq hE p yU d, openSpacetime4_atlasField_eq hE p yU e]
      change matrixBilinCLM4 (g y) d e = bilinForm4 (g y) d e
      exact matrixBilinCLM4_apply (g y) d e
    rw [hev.fderiv_eq]
    have ha_decomp : a = ∑ μ : Fin 4, a μ • basisVec4 μ := by
      ext μ
      change a μ = (∑ x : Fin 4, a x • basisVec4 x) μ
      have hsum_ap : (∑ x : Fin 4, a x • basisVec4 x) μ =
          ∑ x : Fin 4, a x * basisVec4 x μ := by
        change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (∑ x : Fin 4, a x • basisVec4 x) μ = _
        rw [map_sum]
        simp
      rw [hsum_ap]
      simp [basisVec4_coord_ite]
    conv_lhs => rw [ha_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    have hsum_fderiv :
        HasFDerivAt (fun y : Vec4 => bilinForm4 (g y) d e)
          (∑ α : Fin 4, ∑ ν : Fin 4,
            (d α * e ν) • fderiv ℝ (fun y => g y α ν) p.1) p.1 := by
      unfold bilinForm4
      have hfn : (fun y : Vec4 => ∑ α : Fin 4, ∑ ν : Fin 4, g y α ν * d α * e ν) =
          ∑ α ∈ (Finset.univ : Finset (Fin 4)),
            fun y : Vec4 => ∑ ν : Fin 4, (d α * e ν) * g y α ν := by
        funext y
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [hfn]
      refine HasFDerivAt.sum fun α _ => ?_
      have hfn2 : (fun y : Vec4 => ∑ ν : Fin 4, (d α * e ν) * g y α ν) =
          ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
            fun y : Vec4 => (d α * e ν) * g y α ν := by
        funext y; simp only [Finset.sum_apply]
      rw [hfn2]
      refine HasFDerivAt.sum fun ν _ => ?_
      have hg_d : DifferentiableAt ℝ (fun y : Vec4 => g y α ν) p.1 :=
        (((hg_sm α ν).contDiffAt (hE.mem_nhds p.2)).of_le (by simp)).differentiableAt
          (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      exact hg_d.hasFDerivAt.const_mul (d α * e ν)
    rw [hsum_fderiv.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
    unfold pderiv4
    ring
  have hsym_g : ∀ a d : Fin 4, g p.1 a d = g p.1 d a := by
    intro a d
    have := congr_fun (congr_fun (hg_lor p.1 p.2).isSymm d) a
    simpa [Matrix.transpose_apply] using this
  have hsym_pd : ∀ (μ a d : Fin 4),
      pderiv4 μ (fun z => g z a d) p.1 = pderiv4 μ (fun z => g z d a) p.1 := by
    intro μ a d
    have hev : (fun z => g z a d) =ᶠ[𝓝 p.1] (fun z => g z d a) := by
      filter_upwards [hE.mem_nhds p.2] with z hz
      have := congr_fun (congr_fun (hg_lor z hz).isSymm d) a
      simpa [Matrix.transpose_apply] using this
    unfold pderiv4
    rw [hev.fderiv_eq]
  have hlow : ∀ ρ : Fin 4,
      ∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ =
        (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
          (pderiv4 α (fun z => g z ν ρ) p.1 +
           pderiv4 ν (fun z => g z α ρ) p.1 -
           pderiv4 ρ (fun z => g z α ν) p.1) * u α * v ν := by
    intro ρ
    have hk := AtlasChart.koszul c hc G.toPseudoRiemannianMetric D hmet htor hp v u (basisVec4 ρ)
    have hlhs : 2 * G.toPseudoRiemannianMetric.form p
        (D (AtlasChart.field c u) p (AtlasChart.field c v p))
        (AtlasChart.field c (basisVec4 ρ) p) =
        2 * ∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ := by
      congr 1
      have hf_eq : G.toPseudoRiemannianMetric.form p
          (D (AtlasChart.field c u) p (AtlasChart.field c v p))
          (AtlasChart.field c (basisVec4 ρ) p) =
          matrixBilinCLM4 (g p.1)
            (D (AtlasChart.field c u) p (AtlasChart.field c v p) : Vec4)
            (AtlasChart.field c (basisVec4 ρ) p : Vec4) := rfl
      rw [hf_eq, openSpacetime4_atlasField_eq hE p p (basisVec4 ρ), ← hZ_eq,
          matrixBilinCLM4_apply]
      unfold bilinForm4
      calc (∑ τ : Fin 4, ∑ ν : Fin 4, g p.1 τ ν * Z_vec τ * basisVec4 ρ ν)
          = ∑ τ : Fin 4, g p.1 τ ρ * Z_vec τ := by
              refine Finset.sum_congr rfl fun τ _ => ?_
              simp [basisVec4_coord_ite]
        _ = ∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ := by
              refine Finset.sum_congr rfl fun τ _ => by rw [hsym_g τ ρ]
    rw [hlhs, hrate v u (basisVec4 ρ), hrate u (basisVec4 ρ) v, hrate (basisVec4 ρ) v u] at hk
    have ht1 : (∑ μ : Fin 4, v μ * ∑ α : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun z => g z α ν) p.1 * u α * basisVec4 ρ ν) =
        ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α * v ν := by
      calc (∑ μ : Fin 4, v μ * ∑ α : Fin 4, ∑ ν : Fin 4,
            pderiv4 μ (fun z => g z α ν) p.1 * u α * basisVec4 ρ ν)
          = ∑ ν : Fin 4, v ν * ∑ α : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α := by
              refine Finset.sum_congr rfl fun ν _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun α _ => ?_
              simp [basisVec4_coord_ite]
        _ = ∑ ν : Fin 4, ∑ α : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α * v ν := by
              refine Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α * v ν :=
              Finset.sum_comm
    have ht2 : (∑ μ : Fin 4, u μ * ∑ α : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun z => g z α ν) p.1 * basisVec4 ρ α * v ν) =
        ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z ν ρ) p.1 * u α * v ν := by
      calc (∑ α : Fin 4, u α * ∑ τ : Fin 4, ∑ ν : Fin 4,
            pderiv4 α (fun z => g z τ ν) p.1 * basisVec4 ρ τ * v ν)
          = ∑ α : Fin 4, u α * ∑ ν : Fin 4, pderiv4 α (fun z => g z ν ρ) p.1 * v ν := by
              refine Finset.sum_congr rfl fun α _ => ?_
              congr 1
              rw [Finset.sum_eq_single ρ]
              · simp only [basisVec4_coord_ite, ↓reduceIte, mul_one]
                refine Finset.sum_congr rfl fun ν _ => by rw [hsym_pd α ρ ν]
              · intro τ _ hτ; simp [basisVec4_coord_ite, hτ]
              · intro h; exact False.elim (h (Finset.mem_univ ρ))
        _ = ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z ν ρ) p.1 * u α * v ν := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ => by ring
    have ht3 : (∑ μ : Fin 4, basisVec4 ρ μ * ∑ α : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun z => g z α ν) p.1 * v α * u ν) =
        ∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ρ (fun z => g z α ν) p.1 * u α * v ν := by
      rw [Finset.sum_eq_single ρ]
      · simp only [basisVec4_coord_ite, ↓reduceIte, one_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [hsym_pd ρ ν α]; ring
      · intro μ _ hμ; simp [basisVec4_coord_ite, hμ]
      · intro h; exact False.elim (h (Finset.mem_univ ρ))
    rw [ht1, ht2, ht3] at hk
    have hrhs :
        (∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ν (fun z => g z α ρ) p.1 * u α * v ν) +
        (∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z ν ρ) p.1 * u α * v ν) -
        (∑ α : Fin 4, ∑ ν : Fin 4, pderiv4 ρ (fun z => g z α ν) p.1 * u α * v ν) =
        ∑ α : Fin 4, ∑ ν : Fin 4,
          (pderiv4 α (fun z => g z ν ρ) p.1 +
           pderiv4 ν (fun z => g z α ρ) p.1 -
           pderiv4 ρ (fun z => g z α ν) p.1) * u α * v ν := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hrhs] at hk
    linarith
  have hu_det : IsUnit (g p.1).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg_lor p.1 p.2).det_neg)
  have hinv_mul : ∀ σ τ : Fin 4,
      ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * g p.1 ρ τ = if σ = τ then 1 else 0 := by
    intro σ τ
    have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g p.1) hu_det) σ) τ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc Z_vec σ
      = ∑ τ : Fin 4, (if σ = τ then (1 : ℝ) else 0) * Z_vec τ := by simp
    _ = ∑ τ : Fin 4, (∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * g p.1 ρ τ) * Z_vec τ := by
          refine Finset.sum_congr rfl fun τ _ => by rw [hinv_mul σ τ]
    _ = ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * (∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ) := by
          calc (∑ τ : Fin 4, (∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * g p.1 ρ τ) * Z_vec τ)
              = ∑ τ : Fin 4, ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * (g p.1 ρ τ * Z_vec τ) := by
                  refine Finset.sum_congr rfl fun τ _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ρ _ => by ring
            _ = ∑ ρ : Fin 4, ∑ τ : Fin 4, (g p.1)⁻¹ σ ρ * (g p.1 ρ τ * Z_vec τ) :=
                  Finset.sum_comm
            _ = ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ * (∑ τ : Fin 4, g p.1 ρ τ * Z_vec τ) := by
                  refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.mul_sum]
    _ = ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ *
          ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
            (pderiv4 α (fun z => g z ν ρ) p.1 +
             pderiv4 ν (fun z => g z α ρ) p.1 -
             pderiv4 ρ (fun z => g z α ν) p.1) * u α * v ν) := by
          refine Finset.sum_congr rfl fun ρ _ => by rw [hlow ρ]
    _ = ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g p.1 σ α ν * u α * v ν := by
          unfold christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
          calc (∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ *
                ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                  (pderiv4 α (fun z => g z ν ρ) p.1 +
                   pderiv4 ν (fun z => g z α ρ) p.1 -
                   pderiv4 ρ (fun z => g z α ν) p.1) * u α * v ν))
              = ∑ ρ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
                  (1 / 2 : ℝ) * ((g p.1)⁻¹ σ ρ *
                    (pderiv4 α (fun z => g z ν ρ) p.1 +
                     pderiv4 ν (fun z => g z α ρ) p.1 -
                     pderiv4 ρ (fun z => g z α ν) p.1)) * u α * v ν := by
                    refine Finset.sum_congr rfl fun ρ _ => ?_
                    rw [← mul_assoc, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ν _ => by ring
            _ = ∑ α : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
                  (1 / 2 : ℝ) * ((g p.1)⁻¹ σ ρ *
                    (pderiv4 α (fun z => g z ν ρ) p.1 +
                     pderiv4 ν (fun z => g z α ρ) p.1 -
                     pderiv4 ρ (fun z => g z α ν) p.1)) * u α * v ν :=
                    Finset.sum_comm
            _ = ∑ α : Fin 4, ∑ ν : Fin 4,
                  ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g p.1)⁻¹ σ ρ *
                    (pderiv4 α (fun z => g z ν ρ) p.1 +
                     pderiv4 ν (fun z => g z α ρ) p.1 -
                     pderiv4 ρ (fun z => g z α ν) p.1)) * u α * v ν := by
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun ν _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-- Every `TruthMines.Core` geodesic `IsGeodesicOn D γ J` (`IsOpen J`) on `OpenSpacetime4 E hE`
satisfies the coordinate `christoffel4` geodesic ODE on `J`. -/
theorem coreGeodesicOn_christoffel_ode4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : OpenSpacetime4 E hE → Type _)}
    (hmet : (coreLorentzianMetric4 hE hg_sm hg_lor).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0)
    {γ : ℝ → OpenSpacetime4 E hE} {J : Set ℝ} (hJ : IsOpen J)
    (hgeo : IsGeodesicOn D γ J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (γ s).1) J ∧
    ∀ s ∈ J, ∀ σ : Fin 4,
      HasDerivAt (fun u => deriv (fun w => (γ w).1) u σ)
        (-∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (γ s).1 σ α ν *
            deriv (fun w => (γ w).1) s α *
            deriv (fun w => (γ w).1) s ν) s := by
  let U := OpenSpacetime4 E hE
  let γ_raw : ℝ → Vec4 := fun s => (γ s).1
  have hsm_raw : ∀ s ∈ J, ContDiffAt ℝ (⊤ : ℕ∞) γ_raw s := by
    intro s hs
    exact contMDiffAt_iff_contDiffAt.mp
      ((openSpacetime4_sub_val_smooth U (γ s)).comp s (hgeo.1.contMDiffAt (hJ.mem_nhds hs)))
  refine ⟨fun s hs => (hsm_raw s hs).contDiffWithinAt, ?_⟩
  intro s hs σ
  let c := chartAt Vec4 (γ s)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ U := IsManifold.chart_mem_maximalAtlas (γ s)
  have hp : γ s ∈ c.source := by simp [c, TopologicalSpace.Opens.chartAt_eq]
  have hvel_eq : chartVelocity c γ =ᶠ[𝓝 s] deriv γ_raw := by
    filter_upwards [hJ.mem_nhds hs] with u hu
    unfold chartVelocity
    rw [openSpacetime4_mvfderiv_chartAt_eq hE (γ s) (γ u)]
    exact openSpacetime4_curveVelocity_eq_deriv U (hgeo.1.contMDiffAt (hJ.mem_nhds hu))
  have hrate := hgeo.2 c hc s hs hp
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [← AtlasChart.connectionSymbol_apply b.toBasis c hc D hp] at hrate
  have hrate_raw : HasDerivAt (deriv γ_raw)
      (-AtlasChart.connectionSymbol b.toBasis c D (γ s) (deriv γ_raw s) (deriv γ_raw s)) s := by
    have h1 := hrate.congr_of_eventuallyEq hvel_eq.symm
    rwa [hvel_eq.self_of_nhds] at h1
  have hproj : HasDerivAt (fun u => deriv γ_raw u σ)
      ((vec4CoordCLM σ)
        (-AtlasChart.connectionSymbol b.toBasis c D (γ s) (deriv γ_raw s) (deriv γ_raw s))) s :=
    (vec4CoordCLM σ).hasFDerivAt.comp_hasDerivAt s hrate_raw
  have hval : (vec4CoordCLM σ)
      (-AtlasChart.connectionSymbol b.toBasis c D (γ s) (deriv γ_raw s) (deriv γ_raw s)) =
      -∑ α : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (γ_raw s) σ α ν * deriv γ_raw s α * deriv γ_raw s ν := by
    rw [map_neg]
    congr 1
    exact openSpacetime4_connectionSymbol_eq_christoffel4 hE hg_sm hg_lor hmet htor
      b.toBasis (γ s) (deriv γ_raw s) (deriv γ_raw s) σ
  rw [hval] at hproj
  exact hproj

/-- Inverse-metric decomposition `M⁻¹ = e₁ e₁ᵀ + e₂ e₂ᵀ - L L̄ᵀ - L̄ Lᵀ` for any 4D Lorentzian
matrix `M`, nonzero null vector `L`, and two `M`-orthonormal screen vectors `e₁, e₂ ⊥ L`. -/
lemma lorentzian_null_screen_inv_decomp4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {L e₁ e₂ : Vec4}
    (hL_ne : L ≠ 0) (hL_null : quadForm4 M L = 0)
    (he₁_norm : quadForm4 M e₁ = 1) (he₂_norm : quadForm4 M e₂ = 1)
    (he₁₂ : bilinForm4 M e₁ e₂ = 0)
    (he₁L : bilinForm4 M e₁ L = 0) (he₂L : bilinForm4 M e₂ L = 0) :
    ∃ L_bar : Vec4,
      quadForm4 M L_bar = 0 ∧
      bilinForm4 M L L_bar = -1 ∧
      bilinForm4 M e₁ L_bar = 0 ∧
      bilinForm4 M e₂ L_bar = 0 ∧
      ∀ ρ μ : Fin 4,
        M⁻¹ ρ μ = e₁ ρ * e₁ μ + e₂ ρ * e₂ μ - L ρ * L_bar μ - L_bar ρ * L μ := by
  have hsym := bilinForm4_symm_of_isSymm hM.isSymm
  obtain ⟨T₀, hT₀, hT₀_orth_pos⟩ := isLorentzianMatrix4_index_one hM
  have hT₀L_ne : bilinForm4 M T₀ L ≠ 0 :=
    fun h0 => ne_of_gt (hT₀_orth_pos L h0 hL_ne) hL_null
  let a₁ : ℝ := bilinForm4 M T₀ e₁
  let a₂ : ℝ := bilinForm4 M T₀ e₂
  let T_perp : Vec4 := T₀ - a₁ • e₁ - a₂ • e₂
  have h21 : bilinForm4 M e₂ e₁ = 0 := by rw [hsym]; exact he₁₂
  have hTp_e₁ : bilinForm4 M T_perp e₁ = 0 := by
    dsimp [T_perp]
    rw [bilinForm4_sub_left_qh, bilinForm4_sub_left_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_left_qh]
    change a₁ - a₁ * quadForm4 M e₁ - a₂ * bilinForm4 M e₂ e₁ = 0
    rw [he₁_norm, h21]; ring
  have hTp_e₂ : bilinForm4 M T_perp e₂ = 0 := by
    dsimp [T_perp]
    rw [bilinForm4_sub_left_qh, bilinForm4_sub_left_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_left_qh]
    change a₂ - a₁ * bilinForm4 M e₁ e₂ - a₂ * quadForm4 M e₂ = 0
    rw [he₁₂, he₂_norm]; ring
  have hTp_L : bilinForm4 M T_perp L = bilinForm4 M T₀ L := by
    dsimp [T_perp]
    rw [bilinForm4_sub_left_qh, bilinForm4_sub_left_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_left_qh, he₁L, he₂L]
    ring
  let c : ℝ := bilinForm4 M T_perp L
  have hc_ne : c ≠ 0 := by dsimp [c]; rwa [hTp_L]
  let q : ℝ := quadForm4 M T_perp
  let L_bar : Vec4 := (-(1 / c)) • T_perp + (q / (2 * c ^ 2)) • L
  have hLTp : bilinForm4 M L T_perp = c := hsym L T_perp
  have hLb_null : quadForm4 M L_bar = 0 := by
    change bilinForm4 M L_bar L_bar = 0
    dsimp [L_bar]
    rw [bilinForm4_add_left_qh, bilinForm4_add_right_qh, bilinForm4_add_right_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_right_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_right_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_right_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_right_qh]
    change (-(1 / c)) * (-(1 / c) * q) + (-(1 / c)) * ((q / (2 * c ^ 2)) * c) +
      ((q / (2 * c ^ 2)) * (-(1 / c) * bilinForm4 M L T_perp) +
       (q / (2 * c ^ 2)) * ((q / (2 * c ^ 2)) * quadForm4 M L)) = 0
    rw [hLTp, hL_null]
    field_simp [hc_ne]; ring
  have hLLb : bilinForm4 M L L_bar = -1 := by
    dsimp [L_bar]
    rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh, bilinForm4_smul_right_qh, hLTp]
    change (-(1 / c)) * c + (q / (2 * c ^ 2)) * quadForm4 M L = -1
    rw [hL_null]
    field_simp [hc_ne]; ring
  have he₁Lb : bilinForm4 M e₁ L_bar = 0 := by
    have he₁Tp : bilinForm4 M e₁ T_perp = 0 := by rw [hsym]; exact hTp_e₁
    dsimp [L_bar]
    rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh, bilinForm4_smul_right_qh, he₁Tp, he₁L]
    ring
  have he₂Lb : bilinForm4 M e₂ L_bar = 0 := by
    have he₂Tp : bilinForm4 M e₂ T_perp = 0 := by rw [hsym]; exact hTp_e₂
    dsimp [L_bar]
    rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh, bilinForm4_smul_right_qh, he₂Tp, he₂L]
    ring
  refine ⟨L_bar, hLb_null, hLLb, he₁Lb, he₂Lb, ?_⟩
  let colVec : Fin 4 → Vec4 := ![e₁, e₂, L, L_bar]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun ρ i => colVec i ρ
  let J : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
  have hJJ : J * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_four]
  have hdetJ : J.det ≠ 0 := by
    have h1 := congrArg Matrix.det hJJ
    rw [Matrix.det_mul, Matrix.det_one] at h1
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hBMB : Bᵀ * M * B = J := by
    have hentry : ∀ i j : Fin 4, (Bᵀ * M * B) i j = bilinForm4 M (colVec i) (colVec j) := by
      intro i j
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, bilinForm4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => by ring
    ext i j
    rw [hentry i j]
    have hLe₁ : bilinForm4 M L e₁ = 0 := by rw [hsym]; exact he₁L
    have hLe₂ : bilinForm4 M L e₂ = 0 := by rw [hsym]; exact he₂L
    have hLbe₁ : bilinForm4 M L_bar e₁ = 0 := by rw [hsym]; exact he₁Lb
    have hLbe₂ : bilinForm4 M L_bar e₂ = 0 := by rw [hsym]; exact he₂Lb
    have hLbL : bilinForm4 M L_bar L = -1 := by rw [hsym]; exact hLLb
    fin_cases i <;> fin_cases j <;>
      simpa [colVec, J, quadForm4]
  have huB : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hB0
    have hd := congrArg Matrix.det hBMB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB0, zero_mul, zero_mul] at hd
    exact hdetJ hd.symm
  have huBt : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  let N : Matrix (Fin 4) (Fin 4) ℝ := B * J * Bᵀ
  have hBMNB : Bᵀ * (M * N * M) * B = Bᵀ * M * B := by
    calc Bᵀ * (M * N * M) * B
        = (Bᵀ * M * B) * J * (Bᵀ * M * B) := by
            dsimp [N]; simp only [Matrix.mul_assoc]
      _ = J * J * J := by rw [hBMB]
      _ = J := by rw [hJJ, Matrix.one_mul]
      _ = Bᵀ * M * B := hBMB.symm
  have hMNM : M * N * M = M := by
    calc M * N * M
        = ((Bᵀ)⁻¹ * Bᵀ) * (M * N * M) * (B * B⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ huBt, Matrix.mul_nonsing_inv _ huB,
                Matrix.one_mul, Matrix.mul_one]
      _ = (Bᵀ)⁻¹ * (Bᵀ * (M * N * M) * B) * B⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (Bᵀ)⁻¹ * (Bᵀ * M * B) * B⁻¹ := by rw [hBMNB]
      _ = ((Bᵀ)⁻¹ * Bᵀ) * M * (B * B⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = M := by
            rw [Matrix.nonsing_inv_mul _ huBt, Matrix.mul_nonsing_inv _ huB,
                Matrix.one_mul, Matrix.mul_one]
  have hN_eq : M⁻¹ = N := by
    calc M⁻¹
        = (M⁻¹ * M) * M⁻¹ := by rw [Matrix.nonsing_inv_mul _ huM, Matrix.one_mul]
      _ = M⁻¹ * (M * N * M) * M⁻¹ := by rw [hMNM]
      _ = (M⁻¹ * M) * N * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = N := by
            rw [Matrix.nonsing_inv_mul _ huM, Matrix.mul_nonsing_inv _ huM,
                Matrix.one_mul, Matrix.mul_one]
  intro ρ μ
  rw [hN_eq]
  dsimp [N, B, J, colVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Vacuum Transverse Null-Screen Riemann Trace Identity**:
in 4D pure vacuum (`ricci4 g x = 0`), for any nonzero null vector `L` at `x ∈ Ω` and any two
`g(x)`-orthonormal vectors `e₁, e₂` orthogonal to `L`, the 2-screen sectional-curvature trace
`∑_{a=1}^2 g_x(R(e_a, L) e_a, L)` vanishes identically (`= - ∑_{α,ν} ricci4 g x α ν L^α L^ν = 0`). -/
theorem vacuum_null_screen_riemann_trace_zero4
    {g : Sym2Field4} {Ω : Set Vec4} (hvac : SatisfiesEinsteinVacuum4 g Ω)
    {x : Vec4} (hx : x ∈ Ω)
    {L e₁ e₂ : Vec4}
    (hL_ne : L ≠ 0) (hL_null : quadForm4 (g x) L = 0)
    (he₁_norm : quadForm4 (g x) e₁ = 1) (he₂_norm : quadForm4 (g x) e₂ = 1)
    (he₁₂ : bilinForm4 (g x) e₁ e₂ = 0)
    (he₁L : bilinForm4 (g x) e₁ L = 0) (he₂L : bilinForm4 (g x) e₂ L = 0) :
    (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      g x α σ * riemann4 g x σ ρ μ ν * L α * e₁ ρ * e₁ μ * L ν) +
    (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      g x α σ * riemann4 g x σ ρ μ ν * L α * e₂ ρ * e₂ μ * L ν) = 0 := by
  obtain ⟨L_bar, _, _, _, _, hinv⟩ :=
    lorentzian_null_screen_inv_decomp4 (hvac.lorentzian x hx) hL_ne hL_null
      he₁_norm he₂_norm he₁₂ he₁L he₂L
  let Rlow : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α ρ μ ν =>
    ∑ σ : Fin 4, g x α σ * riemann4 g x σ ρ μ ν
  have hsymm_riem := riemann4_algebraic_symmetries hvac.isOpen_domain hvac.smooth
    (fun z hz => (hvac.lorentzian z hz).isSymm)
    (fun z hz => (hvac.lorentzian z hz).det_neg.ne) hx
  have hskew12 : ∀ a b c d : Fin 4, Rlow b a c d = -Rlow a b c d := hsymm_riem.2.2.1
  have hskew34 : ∀ a b c d : Fin 4, Rlow a b d c = -Rlow a b c d := hsymm_riem.2.1
  have hnull1 : ∀ u : Vec4,
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * L ρ * u μ * L ν) = 0 := by
    intro u
    have h1 : (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * L ρ * u μ * L ν) =
      -(∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * L ρ * u μ * L ν) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hskew12 α ρ μ ν]
      ring
    linarith
  have hnull2 : ∀ u : Vec4,
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * u ρ * L μ * L ν) = 0 := by
    intro u
    have h1 : (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * u ρ * L μ * L ν) =
      -(∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * u ρ * L μ * L ν) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hskew34 α ρ μ ν]
      ring
    linarith
  have hrew : ∀ v : Vec4,
      (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        g x α σ * riemann4 g x σ ρ μ ν * L α * v ρ * v μ * L ν) =
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * v ρ * v μ * L ν) := by
    intro v
    refine Finset.sum_congr rfl fun α _ => ?_
    calc (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            g x α σ * riemann4 g x σ ρ μ ν * L α * v ρ * v μ * L ν)
        = ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            g x α σ * riemann4 g x σ ρ μ ν * L α * v ρ * v μ * L ν :=
            Finset.sum_comm
      _ = ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            Rlow α ρ μ ν * L α * v ρ * v μ * L ν := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => ?_
            dsimp [Rlow]
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  rw [hrew e₁, hrew e₂]
  have htot :
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * e₁ ρ * e₁ μ * L ν) +
      (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * L α * e₂ ρ * e₂ μ * L ν) =
      ∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν := by
    have hsub :
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν) =
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * L α * e₁ ρ * e₁ μ * L ν) +
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * L α * e₂ ρ * e₂ μ * L ν) -
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * L α * L ρ * L_bar μ * L ν) -
        (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * L α * L_bar ρ * L μ * L ν) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hinv ρ μ]; ring
    rw [hsub, hnull1 L_bar, hnull2 L_bar]
    ring
  rw [htot]
  have hu_det : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hvac.lorentzian x hx).det_neg)
  have hinv_symm : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := by
    intro a b
    have h1 : ((g x)⁻¹)ᵀ = ((g x)ᵀ)⁻¹ := Matrix.transpose_nonsing_inv (g x)
    have h2 : (g x)ᵀ = g x := (hvac.lorentzian x hx).isSymm
    have := congr_fun (congr_fun h1 b) a
    rw [h2] at this
    simpa [Matrix.transpose_apply] using this
  have hinv_g : ∀ μ σ : Fin 4,
      ∑ α : Fin 4, (g x)⁻¹ μ α * g x α σ = if μ = σ then 1 else 0 := by
    intro μ σ
    have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu_det) μ) σ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have htrace_ric : ∀ α ν : Fin 4,
      (∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow α ρ μ ν * (g x)⁻¹ ρ μ) = -ricci4 g x α ν := by
    intro α ν
    calc (∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow α ρ μ ν * (g x)⁻¹ ρ μ)
        = -(∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow ρ α μ ν * (g x)⁻¹ ρ μ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [hskew12 ρ α μ ν]; ring
      _ = -(∑ μ : Fin 4, ∑ σ : Fin 4,
            (∑ ρ : Fin 4, (g x)⁻¹ μ ρ * g x ρ σ) * riemann4 g x σ α μ ν) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => ?_
            calc (∑ ρ : Fin 4, Rlow ρ α μ ν * (g x)⁻¹ ρ μ)
                = ∑ ρ : Fin 4, ∑ σ : Fin 4,
                    ((g x)⁻¹ μ ρ * g x ρ σ) * riemann4 g x σ α μ ν := by
                    refine Finset.sum_congr rfl fun ρ _ => ?_
                    dsimp [Rlow]
                    rw [hinv_symm ρ μ, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun σ _ => by ring
              _ = ∑ σ : Fin 4, (∑ ρ : Fin 4, (g x)⁻¹ μ ρ * g x ρ σ) * riemann4 g x σ α μ ν := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]
      _ = -ricci4 g x α ν := by
            congr 1
            unfold ricci4 TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
            refine Finset.sum_congr rfl fun μ _ => ?_
            simp [hinv_g μ]
  calc (∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν)
      = ∑ α : Fin 4, ∑ ν : Fin 4,
          (∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow α ρ μ ν * (g x)⁻¹ ρ μ) * L α * L ν := by
          refine Finset.sum_congr rfl fun α _ => ?_
          calc (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                  Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν)
              = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4,
                  Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν := by
                  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
            _ = ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
                  Rlow α ρ μ ν * (g x)⁻¹ ρ μ * L α * L ν :=
                  Finset.sum_comm
            _ = ∑ ν : Fin 4, (∑ ρ : Fin 4, ∑ μ : Fin 4, Rlow α ρ μ ν * (g x)⁻¹ ρ μ) * L α * L ν := by
                  refine Finset.sum_congr rfl fun ν _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ α : Fin 4, ∑ ν : Fin 4, (-ricci4 g x α ν) * L α * L ν := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
          rw [htrace_ric α ν]
    _ = 0 := by
          refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun ν _ => ?_
          rw [hvac.ricci_zero x hx α ν]
          ring


/-! ### 2. Pullback Covariant Acceleration, Asymptotic End Bounds, and Second Variation -/

/-- Coordinate covariant acceleration vector `a^σ + ∑_{α,ν} Γ^σ_{αν}(x) v^α v^ν` on `Vec4`. -/
def covAccelVec4 (g : Sym2Field4) (x v a : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    a σ + ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * v α * v ν

lemma vec4_hasDerivAt_iff_coords {f : ℝ → Vec4} {v : Vec4} {s : ℝ} :
    HasDerivAt f v s ↔ ∀ μ : Fin 4, HasDerivAt (fun u => f u μ) (v μ) s := by
  constructor
  · intro h μ
    exact (vec4CoordCLM μ).hasFDerivAt.comp_hasDerivAt s h
  · intro h
    have hsum : HasDerivAt (fun u => ∑ μ : Fin 4, (f u μ) • basisVec4 μ)
        (∑ μ : Fin 4, (v μ) • basisVec4 μ) s := by
      have hfn : (fun u => ∑ μ : Fin 4, (f u μ) • basisVec4 μ) =
          ∑ μ ∈ (Finset.univ : Finset (Fin 4)), fun u => (f u μ) • basisVec4 μ := by
        funext u; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun μ _ => (h μ).smul_const (basisVec4 μ)
    have hdecomp : ∀ w : Vec4, (∑ μ : Fin 4, (w μ) • basisVec4 μ) = w := by
      intro w; ext μ
      change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (∑ k : Fin 4, (w k) • basisVec4 k) μ = w μ
      rw [map_sum]; simp [basisVec4_coord_ite]
    have hfn_eq : (fun u => ∑ μ : Fin 4, (f u μ) • basisVec4 μ) = f :=
      funext fun u => hdecomp (f u)
    rw [hfn_eq, hdecomp v] at hsum
    exact hsum

lemma deriv_vec4_coord_eq {f : ℝ → Vec4} {s : ℝ} (hd : DifferentiableAt ℝ f s) (μ : Fin 4) :
    deriv f s μ = deriv (fun u => f u μ) s := by
  exact (((vec4CoordCLM μ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv).symm

lemma fderiv_apply_eq_sum_pderiv4_qh {f : Vec4 → ℝ} {x : Vec4}
    (_hf : DifferentiableAt ℝ f x) (u : Vec4) :
    fderiv ℝ f x u = ∑ μ : Fin 4, u μ * pderiv4 μ f x := by
  have hu_decomp : u = ∑ μ : Fin 4, u μ • basisVec4 μ := by
    ext μ
    change u μ = (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (∑ k : Fin 4, u k • basisVec4 k) μ
    rw [map_sum]; simp [basisVec4_coord_ite]
  conv_lhs => rw [hu_decomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

lemma fderiv_vec4_coord_eq_sum_pderiv4 {Φ : Vec4 → Vec4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (u : Vec4) (m : Fin 4) :
    (fderiv ℝ Φ x u) m = ∑ a : Fin 4, jacobianMat4 Φ x m a * u a := by
  have hm : DifferentiableAt ℝ (fun z => Φ z m) x :=
    (vec4CoordCLM m).differentiableAt.comp x hΦ
  have hcomp : fderiv ℝ (fun z => Φ z m) x = (vec4CoordCLM m).comp (fderiv ℝ Φ x) :=
    ((vec4CoordCLM m).hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  have h1 := congrArg (fun L : Vec4 →L[ℝ] ℝ => L u) hcomp
  dsimp [vec4CoordCLM] at h1
  rw [← h1, fderiv_apply_eq_sum_pderiv4_qh hm u]
  unfold jacobianMat4
  refine Finset.sum_congr rfl fun a _ => by ring

lemma pullbackSym2_4_bilinForm4_eq {Φ : Vec4 → Vec4} {g : Sym2Field4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (u v : Vec4) :
    bilinForm4 (pullbackSym2_4 Φ g x) u v =
      bilinForm4 (g (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) := by
  unfold pullbackSym2_4 bilinForm4
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc (∑ a : Fin 4, ∑ b : Fin 4,
          (∑ τ : Fin 4, (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) *
            jacobianMat4 Φ x τ b) * u a * v b)
      = ∑ σ : Fin 4, ∑ τ : Fin 4,
          g (Φ x) σ τ *
            (∑ a : Fin 4, jacobianMat4 Φ x σ a * u a) *
            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
          calc (∑ a : Fin 4, ∑ b : Fin 4,
                  (∑ τ : Fin 4, (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) *
                    jacobianMat4 Φ x τ b) * u a * v b)
              = ∑ a : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
                  jacobianMat4 Φ x σ a * g (Φ x) σ τ * u a *
                    (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  calc (∑ b : Fin 4,
                          (∑ τ : Fin 4, (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) *
                            jacobianMat4 Φ x τ b) * u a * v b)
                      = ∑ b : Fin 4, ∑ τ : Fin 4,
                          (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) * u a *
                            (jacobianMat4 Φ x τ b * v b) := by
                          refine Finset.sum_congr rfl fun b _ => ?_
                          rw [Finset.sum_mul, Finset.sum_mul]
                          refine Finset.sum_congr rfl fun τ _ => by ring
                    _ = ∑ τ : Fin 4,
                          (∑ σ : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ) * u a *
                            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                          rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl fun τ _ => by rw [← Finset.mul_sum]
                    _ = ∑ τ : Fin 4, ∑ σ : Fin 4,
                          jacobianMat4 Φ x σ a * g (Φ x) σ τ * u a *
                            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                          refine Finset.sum_congr rfl fun τ _ => ?_
                          rw [Finset.sum_mul, Finset.sum_mul]
            _ = ∑ σ : Fin 4, ∑ τ : Fin 4,
                  g (Φ x) σ τ *
                    (∑ a : Fin 4, jacobianMat4 Φ x σ a * u a) *
                    (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                  rw [Finset.sum_comm]
                  calc (∑ τ : Fin 4, ∑ a : Fin 4, ∑ σ : Fin 4,
                          jacobianMat4 Φ x σ a * g (Φ x) σ τ * u a *
                            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b))
                      = ∑ τ : Fin 4, ∑ σ : Fin 4,
                          g (Φ x) σ τ *
                            (∑ a : Fin 4, jacobianMat4 Φ x σ a * u a) *
                            (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                          refine Finset.sum_congr rfl fun τ _ => ?_
                          rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl fun σ _ => ?_
                          calc (∑ a : Fin 4, jacobianMat4 Φ x σ a * g (Φ x) σ τ * u a *
                                  (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b))
                              = ∑ a : Fin 4, (g (Φ x) σ τ * (jacobianMat4 Φ x σ a * u a)) *
                                  (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                                  refine Finset.sum_congr rfl fun a _ => by ring
                            _ = g (Φ x) σ τ * (∑ a : Fin 4, jacobianMat4 Φ x σ a * u a) *
                                  (∑ b : Fin 4, jacobianMat4 Φ x τ b * v b) := by
                                  rw [← Finset.sum_mul, ← Finset.mul_sum]
                    _ = _ := Finset.sum_comm
    _ = ∑ σ : Fin 4, ∑ τ : Fin 4,
          g (Φ x) σ τ * (fderiv ℝ Φ x u) σ * (fderiv ℝ Φ x v) τ := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
          rw [fderiv_vec4_coord_eq_sum_pderiv4 hΦ u σ, fderiv_vec4_coord_eq_sum_pderiv4 hΦ v τ]

/-- Lowered identity for `bilinForm4 (g x) (covAccelVec4 g x v a) w` whenever `(g x)` is
symmetric and invertible. -/
lemma bilinForm4_covAccelVec4_eq {g : Sym2Field4} {x : Vec4}
    (hsym : (g x).IsSymm) (hdet : (g x).det ≠ 0) (v a w : Vec4) :
    bilinForm4 (g x) (covAccelVec4 g x v a) w =
      bilinForm4 (g x) a w +
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 α (fun z => g z ν τ) x * v α * v ν * w τ) -
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 τ (fun z => g z α ν) x * v α * v ν * w τ := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hu
  have hsym_entry : ∀ μ ν : Fin 4, g x μ ν = g x ν μ := by
    intro μ ν
    have := congr_fun (congr_fun hsym ν) μ
    simpa [Matrix.transpose_apply] using this
  have hrow : ∀ τ ρ : Fin 4, ∑ σ : Fin 4, g x σ τ * (g x)⁻¹ σ ρ = if τ = ρ then 1 else 0 := by
    intro τ ρ
    have h1 := congr_fun (congr_fun hmul τ) ρ
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => by rw [hsym_entry σ τ]
  have hsplit : covAccelVec4 g x v a =
      a + (WithLp.equiv 2 (Fin 4 → ℝ)).symm
        (fun σ => ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * v α * v ν) := by
    ext σ; rfl
  rw [hsplit, bilinForm4_add_left_qh]
  let Γv : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    (fun σ => ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * v α * v ν)
  have hΓw : bilinForm4 (g x) Γv w =
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        (pderiv4 α (fun z => g z ν τ) x +
         pderiv4 ν (fun z => g z α τ) x -
         pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ := by
    unfold bilinForm4
    calc (∑ σ : Fin 4, ∑ τ : Fin 4, g x σ τ * Γv σ * w τ)
        = ∑ τ : Fin 4, w τ * (∑ σ : Fin 4, g x σ τ * Γv σ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by ring
      _ = ∑ τ : Fin 4, w τ *
            ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
              (pderiv4 α (fun z => g z ν τ) x +
               pderiv4 ν (fun z => g z α τ) x -
               pderiv4 τ (fun z => g z α ν) x) * v α * v ν) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            congr 1
            have hσ : ∀ σ : Fin 4, Γv σ =
                ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * v α * v ν := fun _ => rfl
            calc (∑ σ : Fin 4, g x σ τ * Γv σ)
                = ∑ σ : Fin 4, ∑ ρ : Fin 4,
                    (g x σ τ * (g x)⁻¹ σ ρ) *
                      ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                        (pderiv4 α (fun z => g z ν ρ) x +
                         pderiv4 ν (fun z => g z α ρ) x -
                         pderiv4 ρ (fun z => g z α ν) x) * v α * v ν) := by
                    refine Finset.sum_congr rfl fun σ _ => ?_
                    rw [hσ σ]
                    unfold christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
                    calc g x σ τ * (∑ α : Fin 4, ∑ ν : Fin 4,
                            ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
                              (pderiv4 α (fun z => g z ν ρ) x +
                               pderiv4 ν (fun z => g z α ρ) x -
                               pderiv4 ρ (fun z => g z α ν) x)) * v α * v ν)
                        = ∑ α : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
                            (g x σ τ * (g x)⁻¹ σ ρ) *
                              ((1 / 2 : ℝ) * ((pderiv4 α (fun z => g z ν ρ) x +
                                pderiv4 ν (fun z => g z α ρ) x -
                                pderiv4 ρ (fun z => g z α ν) x) * v α * v ν)) := by
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun α _ => ?_
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun ν _ => ?_
                            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                            refine Finset.sum_congr rfl fun ρ _ => by ring
                      _ = ∑ ρ : Fin 4,
                            (g x σ τ * (g x)⁻¹ σ ρ) *
                              ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                                (pderiv4 α (fun z => g z ν ρ) x +
                                 pderiv4 ν (fun z => g z α ρ) x -
                                 pderiv4 ρ (fun z => g z α ν) x) * v α * v ν) := by
                            rw [Finset.sum_comm]
                            calc (∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
                                    (g x σ τ * (g x)⁻¹ σ ρ) *
                                      ((1 / 2 : ℝ) * ((pderiv4 α (fun z => g z ν ρ) x +
                                        pderiv4 ν (fun z => g z α ρ) x -
                                        pderiv4 ρ (fun z => g z α ν) x) * v α * v ν)))
                                = ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4,
                                    (g x σ τ * (g x)⁻¹ σ ρ) *
                                      ((1 / 2 : ℝ) * ((pderiv4 α (fun z => g z ν ρ) x +
                                        pderiv4 ν (fun z => g z α ρ) x -
                                        pderiv4 ρ (fun z => g z α ν) x) * v α * v ν)) := by
                                    refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
                              _ = ∑ ρ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                                    (g x σ τ * (g x)⁻¹ σ ρ) *
                                      ((1 / 2 : ℝ) * ((pderiv4 α (fun z => g z ν ρ) x +
                                        pderiv4 ν (fun z => g z α ρ) x -
                                        pderiv4 ρ (fun z => g z α ν) x) * v α * v ν)) :=
                                    Finset.sum_comm
                              _ = _ := by
                                    refine Finset.sum_congr rfl fun ρ _ => ?_
                                    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
                                    refine Finset.sum_congr rfl fun α _ => ?_
                                    rw [Finset.mul_sum, Finset.mul_sum]
              _ = ∑ ρ : Fin 4, (∑ σ : Fin 4, g x σ τ * (g x)⁻¹ σ ρ) *
                    ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                      (pderiv4 α (fun z => g z ν ρ) x +
                       pderiv4 ν (fun z => g z α ρ) x -
                       pderiv4 ρ (fun z => g z α ν) x) * v α * v ν) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul]
              _ = _ := by simp [hrow τ]
      _ = (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
            (pderiv4 α (fun z => g z ν τ) x +
             pderiv4 ν (fun z => g z α τ) x -
             pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ := by
            calc (∑ τ : Fin 4, w τ *
                    ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4,
                      (pderiv4 α (fun z => g z ν τ) x +
                       pderiv4 ν (fun z => g z α τ) x -
                       pderiv4 τ (fun z => g z α ν) x) * v α * v ν))
                = ∑ τ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
                    (1 / 2 : ℝ) *
                      ((pderiv4 α (fun z => g z ν τ) x +
                        pderiv4 ν (fun z => g z α τ) x -
                        pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ) := by
                    refine Finset.sum_congr rfl fun τ _ => ?_
                    rw [← mul_assoc, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ν _ => by ring
              _ = ∑ α : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
                    (1 / 2 : ℝ) *
                      ((pderiv4 α (fun z => g z ν τ) x +
                        pderiv4 ν (fun z => g z α τ) x -
                        pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ) := Finset.sum_comm
              _ = _ := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ν _ => by rw [Finset.mul_sum]
  rw [hΓw]
  have hswap :
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 ν (fun z => g z α τ) x * v α * v ν * w τ) =
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 α (fun z => g z ν τ) x * v α * v ν * w τ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun τ _ => by ring
  have hexpand :
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        (pderiv4 α (fun z => g z ν τ) x +
         pderiv4 ν (fun z => g z α τ) x -
         pderiv4 τ (fun z => g z α ν) x) * v α * v ν * w τ) =
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 α (fun z => g z ν τ) x * v α * v ν * w τ) +
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 ν (fun z => g z α τ) x * v α * v ν * w τ) -
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 τ (fun z => g z α ν) x * v α * v ν * w τ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hexpand, hswap]
  ring

/-- **Chart-Invariance of Paired Covariant Acceleration (`pullback_covAccel_pair_eq4`)**:
for any local smooth map `Φ` with invertible differential at `z₀ = η u₀` and `Φ z₀ ∈ Ω`, pairing
the covariant acceleration of `η` in `g_pb = pullbackSym2_4 Φ g` against `w` equals pairing the
covariant acceleration of `c = Φ ∘ η` in `g` against `fderiv ℝ Φ z₀ w`. -/
theorem pullback_covAccel_pair_eq4
    {Ω U_pb : Set Vec4} (hΩ : IsOpen Ω) (hU_pb : IsOpen U_pb)
    {Φ : Vec4 → Vec4} (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_pb)
    (hΦ_maps : MapsTo Φ U_pb Ω)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hg_lor : IsLorentzianMetric4 g Ω)
    {η : ℝ → Vec4} {u₀ : ℝ}
    (hη_sm : ContDiffAt ℝ (⊤ : ℕ∞) η u₀)
    (hz₀_mem : η u₀ ∈ U_pb)
    (hJ_det : (jacobianMat4 Φ (η u₀)).det ≠ 0)
    (w : Vec4) :
    let g_pb := pullbackSym2_4 Φ g
    let c := Φ ∘ η
    bilinForm4 (g_pb (η u₀))
      (covAccelVec4 g_pb (η u₀) (deriv η u₀) (deriv (deriv η) u₀)) w =
    bilinForm4 (g (c u₀))
      (covAccelVec4 g (c u₀) (deriv c u₀) (deriv (deriv c) u₀))
      (fderiv ℝ Φ (η u₀) w) := by
  intro g_pb c
  let z₀ := η u₀
  let x₀ := Φ z₀
  have hx₀_mem : x₀ ∈ Ω := hΦ_maps hz₀_mem
  have hpb_symm : (g_pb z₀).IsSymm := by
    ext μ ν
    dsimp [g_pb, pullbackSym2_4]
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    have hgs : ∀ σ τ : Fin 4, g x₀ σ τ = g x₀ τ σ := by
      intro σ τ
      have := congr_fun (congr_fun (hg_lor x₀ hx₀_mem).isSymm τ) σ
      simpa [Matrix.transpose_apply] using this
    calc (∑ τ : Fin 4, (∑ σ : Fin 4, jacobianMat4 Φ z₀ σ ν * g x₀ σ τ) * jacobianMat4 Φ z₀ τ μ)
        = ∑ τ : Fin 4, ∑ σ : Fin 4, jacobianMat4 Φ z₀ τ μ * g x₀ τ σ * jacobianMat4 Φ z₀ σ ν := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => by rw [hgs σ τ]; ring
      _ = ∑ σ : Fin 4, ∑ τ : Fin 4, jacobianMat4 Φ z₀ τ μ * g x₀ τ σ * jacobianMat4 Φ z₀ σ ν :=
            Finset.sum_comm
      _ = ∑ σ : Fin 4, (∑ τ : Fin 4, jacobianMat4 Φ z₀ τ μ * g x₀ τ σ) * jacobianMat4 Φ z₀ σ ν := by
            refine Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]
  have hpb_det : (g_pb z₀).det ≠ 0 := by
    dsimp [g_pb, pullbackSym2_4]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ_det (ne_of_lt (hg_lor x₀ hx₀_mem).det_neg)) hJ_det
  have hpb_sm : ∀ μ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => g_pb z μ ν) z₀ := by
    intro μ ν
    dsimp [g_pb, pullbackSym2_4]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine ContDiffAt.sum fun τ _ => ?_
    refine ContDiffAt.mul ?_ ?_
    · refine ContDiffAt.sum fun σ _ => ContDiffAt.mul ?_ ?_
      · unfold jacobianMat4 pderiv4
        have hΦσ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Φ z σ) U_pb :=
          (vec4CoordCLM σ).contDiff.comp_contDiffOn hΦ_sm
        have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => Φ z σ)) z₀ :=
          ((hΦσ.contDiffAt (hU_pb.mem_nhds hz₀_mem)).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp z₀ hfd
      · exact ((hg_sm σ τ).contDiffAt (hΩ.mem_nhds hx₀_mem)).comp z₀
          (hΦ_sm.contDiffAt (hU_pb.mem_nhds hz₀_mem))
    · unfold jacobianMat4 pderiv4
      have hΦτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Φ z τ) U_pb :=
        (vec4CoordCLM τ).contDiff.comp_contDiffOn hΦ_sm
      have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => Φ z τ)) z₀ :=
        ((hΦτ.contDiffAt (hU_pb.mem_nhds hz₀_mem)).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).contDiff.contDiffAt.comp z₀ hfd
  -- Differentiate `F₁(u) = bilinForm4 (g_pb (η u)) (deriv η u) w` at `u₀` in both representations
  let v := deriv η u₀
  let a := deriv (deriv η) u₀
  have hc_sm : ContDiffAt ℝ (⊤ : ℕ∞) c u₀ :=
    (hΦ_sm.contDiffAt (hU_pb.mem_nhds hz₀_mem)).comp u₀ hη_sm
  let vc := deriv c u₀
  let ac := deriv (deriv c) u₀
  have hη_d1 : HasDerivAt η v u₀ :=
    ((hη_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hη_d2 : HasDerivAt (deriv η) a u₀ := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (fderiv ℝ η u) (1 : ℝ)) u₀ :=
      (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp u₀
        (hη_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have heq : deriv η = fun u => (fderiv ℝ η u) (1 : ℝ) := funext fun _ => rfl
    change HasDerivAt (deriv η) (deriv (deriv η) u₀) u₀
    rw [heq]
    exact ((hfd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hc_d1 : HasDerivAt c vc u₀ :=
    ((hc_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hc_d2 : HasDerivAt (deriv c) ac u₀ := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (fderiv ℝ c u) (1 : ℝ)) u₀ :=
      (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp u₀
        (hc_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have heq : deriv c = fun u => (fderiv ℝ c u) (1 : ℝ) := funext fun _ => rfl
    change HasDerivAt (deriv c) (deriv (deriv c) u₀) u₀
    rw [heq]
    exact ((hfd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hvc_eq : vc = fderiv ℝ Φ z₀ v := by
    have hΦ_d : DifferentiableAt ℝ Φ z₀ :=
      ((hΦ_sm.contDiffAt (hU_pb.mem_nhds hz₀_mem)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    exact ((hΦ_d.hasFDerivAt.comp_hasDerivAt u₀ hη_d1).unique hc_d1).symm
  let F₁ : ℝ → ℝ := fun u => bilinForm4 (g_pb (η u)) (deriv η u) w
  have hF₁_lhs : HasDerivAt F₁
      (bilinForm4 (g_pb z₀) a w +
        ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
          pderiv4 α (fun z => g_pb z ν τ) z₀ * v α * v ν * w τ) u₀ := by
    unfold F₁ bilinForm4
    have hterm : ∀ ν τ : Fin 4,
        HasDerivAt (fun u => g_pb (η u) ν τ * deriv η u ν * w τ)
          ((∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ +
            g_pb z₀ ν τ * a ν * w τ) u₀ := by
      intro ν τ
      have hg_d : DifferentiableAt ℝ (fun z => g_pb z ν τ) z₀ :=
        ((hpb_sm ν τ).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      have hg_u : HasDerivAt (fun u => g_pb (η u) ν τ)
          (∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) u₀ := by
        have h1 := hg_d.hasFDerivAt.comp_hasDerivAt u₀ hη_d1
        rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d v] at h1
      have hv_u : HasDerivAt (fun u => deriv η u ν) (a ν) u₀ :=
        (vec4_hasDerivAt_iff_coords.mp hη_d2) ν
      exact ((hg_u.mul hv_u).mul_const (w τ)).congr_deriv (by ring)
    have hsum : HasDerivAt (fun u => ∑ ν : Fin 4, ∑ τ : Fin 4, g_pb (η u) ν τ * deriv η u ν * w τ)
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          ((∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ +
            g_pb z₀ ν τ * a ν * w τ)) u₀ := by
      have hfn : (fun u => ∑ ν : Fin 4, ∑ τ : Fin 4, g_pb (η u) ν τ * deriv η u ν * w τ) =
          ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
            ∑ τ ∈ (Finset.univ : Finset (Fin 4)),
              fun u => g_pb (η u) ν τ * deriv η u ν * w τ := by
        funext u; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun ν _ => HasDerivAt.sum fun τ _ => hterm ν τ
    refine hsum.congr_deriv ?_
    have hadd2 :
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          ((∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ +
            g_pb z₀ ν τ * a ν * w τ)) =
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          (∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ) +
        (∑ ν : Fin 4, ∑ τ : Fin 4, g_pb z₀ ν τ * a ν * w τ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_add_distrib
    rw [hadd2, add_comm]
    congr 1
    calc (∑ ν : Fin 4, ∑ τ : Fin 4,
            (∑ α : Fin 4, v α * pderiv4 α (fun z => g_pb z ν τ) z₀) * v ν * w τ)
        = ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ α : Fin 4,
            pderiv4 α (fun z => g_pb z ν τ) z₀ * v α * v ν * w τ := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ ν : Fin 4, ∑ α : Fin 4, ∑ τ : Fin 4,
            pderiv4 α (fun z => g_pb z ν τ) z₀ * v α * v ν * w τ := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ z₀ := hΦ_sm.contDiffAt (hU_pb.mem_nhds hz₀_mem)
  have hΦ_fderiv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) z₀ :=
    hΦ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hΦ_fderiv_d : DifferentiableAt ℝ (fderiv ℝ Φ) z₀ :=
    (hΦ_fderiv_cd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  let dΦw : ℝ → Vec4 := fun u => fderiv ℝ Φ (η u) w
  have hdΦw_d : HasDerivAt dΦw ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) u₀ := by
    have h1 := hΦ_fderiv_d.hasFDerivAt.comp_hasDerivAt u₀ hη_d1
    exact ((ContinuousLinearMap.apply ℝ Vec4 w).hasFDerivAt.comp_hasDerivAt u₀ h1)
  have hF₁_ev : F₁ =ᶠ[𝓝 u₀] fun u => bilinForm4 (g (c u)) (deriv c u) (dΦw u) := by
    have hev_mem : ∀ᶠ u in 𝓝 u₀, η u ∈ U_pb :=
      hη_d1.continuousAt.preimage_mem_nhds (hU_pb.mem_nhds hz₀_mem)
    have hev_ηd : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ η u := by
      filter_upwards [(hη_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).eventually (by simp)] with u hu
      exact hu.differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    filter_upwards [hev_mem, hev_ηd] with u hu_mem hu_d
    have hΦ_du : DifferentiableAt ℝ Φ (η u) :=
      ((hΦ_sm.contDiffAt (hU_pb.mem_nhds hu_mem)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hdc_u : deriv c u = fderiv ℝ Φ (η u) (deriv η u) :=
      (hΦ_du.hasFDerivAt.comp_hasDerivAt u hu_d.hasDerivAt).deriv
    dsimp [F₁, g_pb, dΦw, c]
    rw [pullbackSym2_4_bilinForm4_eq hΦ_du, hdc_u]
  have hF₁_rhs : HasDerivAt F₁
      (bilinForm4 (g x₀) ac (fderiv ℝ Φ z₀ w) +
        (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
          pderiv4 β (fun z => g z σ ρ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ) +
        bilinForm4 (g x₀) vc ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w)) u₀ := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hF₁_ev
    unfold bilinForm4
    have hterm : ∀ σ ρ : Fin 4,
        HasDerivAt (fun u => g (c u) σ ρ * deriv c u σ * dΦw u ρ)
          (((∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ +
            g x₀ σ ρ * ac σ) * (fderiv ℝ Φ z₀ w) ρ +
            g x₀ σ ρ * vc σ * ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ) u₀ := by
      intro σ ρ
      have hg_d : DifferentiableAt ℝ (fun z => g z σ ρ) x₀ :=
        (((hg_sm σ ρ).contDiffAt (hΩ.mem_nhds hx₀_mem)).of_le (by simp)).differentiableAt
          (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      have hg_u : HasDerivAt (fun u => g (c u) σ ρ)
          (∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) u₀ := by
        have h1 := hg_d.hasFDerivAt.comp_hasDerivAt u₀ hc_d1
        rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d vc] at h1
      have hvc_u : HasDerivAt (fun u => deriv c u σ) (ac σ) u₀ :=
        (vec4_hasDerivAt_iff_coords.mp hc_d2) σ
      have hdΦ_u : HasDerivAt (fun u => dΦw u ρ) (((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ) u₀ :=
        (vec4_hasDerivAt_iff_coords.mp hdΦw_d) ρ
      exact (hg_u.mul hvc_u).mul hdΦ_u
    have hsum : HasDerivAt (fun u => ∑ σ : Fin 4, ∑ ρ : Fin 4, g (c u) σ ρ * deriv c u σ * dΦw u ρ)
        (∑ σ : Fin 4, ∑ ρ : Fin 4,
          (((∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ +
            g x₀ σ ρ * ac σ) * (fderiv ℝ Φ z₀ w) ρ +
            g x₀ σ ρ * vc σ * ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ)) u₀ := by
      have hfn : (fun u => ∑ σ : Fin 4, ∑ ρ : Fin 4, g (c u) σ ρ * deriv c u σ * dΦw u ρ) =
          ∑ σ ∈ (Finset.univ : Finset (Fin 4)),
            ∑ ρ ∈ (Finset.univ : Finset (Fin 4)),
              fun u => g (c u) σ ρ * deriv c u σ * dΦw u ρ := by
        funext u; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun σ _ => HasDerivAt.sum fun ρ _ => hterm σ ρ
    refine hsum.congr_deriv ?_
    have hsplit1 :
        (∑ σ : Fin 4, ∑ ρ : Fin 4,
          (((∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ +
            g x₀ σ ρ * ac σ) * (fderiv ℝ Φ z₀ w) ρ +
            g x₀ σ ρ * vc σ * ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ)) =
        (∑ σ : Fin 4, ∑ ρ : Fin 4, g x₀ σ ρ * ac σ * (fderiv ℝ Φ z₀ w) ρ) +
        (∑ σ : Fin 4, ∑ ρ : Fin 4,
          (∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ * (fderiv ℝ Φ z₀ w) ρ) +
        (∑ σ : Fin 4, ∑ ρ : Fin 4, g x₀ σ ρ * vc σ * ((fderiv ℝ (fderiv ℝ Φ) z₀ v) w) ρ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hsplit1]
    congr 1; congr 1
    calc (∑ σ : Fin 4, ∑ ρ : Fin 4,
            (∑ β : Fin 4, vc β * pderiv4 β (fun z => g z σ ρ) x₀) * vc σ * (fderiv ℝ Φ z₀ w) ρ)
        = ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ β : Fin 4,
            pderiv4 β (fun z => g z σ ρ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ => by ring
      _ = ∑ σ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            pderiv4 β (fun z => g z σ ρ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ := by
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- Differentiate `F₂(t) = (1/2) bilinForm4 (g_pb (z₀ + t • w)) v v` at `t = 0` in both representations
  let F₂ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * bilinForm4 (g_pb (z₀ + t • w)) v v
  have hlin_t : HasDerivAt (fun t : ℝ => z₀ + t • w) w 0 := by
    refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w μ)).const_add (z₀ μ)
  have hF₂_lhs : HasDerivAt F₂
      ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 τ (fun z => g_pb z α ν) z₀ * v α * v ν * w τ) 0 := by
    unfold F₂ bilinForm4
    have hterm : ∀ α ν : Fin 4,
        HasDerivAt (fun t : ℝ => g_pb (z₀ + t • w) α ν * v α * v ν)
          ((∑ τ : Fin 4, w τ * pderiv4 τ (fun z => g_pb z α ν) z₀) * v α * v ν) 0 := by
      intro α ν
      have hg_d : DifferentiableAt ℝ (fun z => g_pb z α ν) z₀ :=
        ((hpb_sm α ν).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      have hg_t : HasDerivAt (fun t : ℝ => g_pb (z₀ + t • w) α ν)
          (∑ τ : Fin 4, w τ * pderiv4 τ (fun z => g_pb z α ν) z₀) 0 := by
        have hz0 : z₀ + (0 : ℝ) • w = z₀ := by simp
        have hat : HasFDerivAt (fun z => g_pb z α ν) (fderiv ℝ (fun z => g_pb z α ν) z₀)
            (z₀ + (0 : ℝ) • w) := by rw [hz0]; exact hg_d.hasFDerivAt
        have h1 := hat.comp_hasDerivAt 0 hlin_t
        rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d w] at h1
      exact (hg_t.mul_const (v α)).mul_const (v ν)
    have hsum : HasDerivAt (fun t : ℝ => ∑ α : Fin 4, ∑ ν : Fin 4, g_pb (z₀ + t • w) α ν * v α * v ν)
        (∑ α : Fin 4, ∑ ν : Fin 4,
          (∑ τ : Fin 4, w τ * pderiv4 τ (fun z => g_pb z α ν) z₀) * v α * v ν) 0 := by
      have hfn : (fun t : ℝ => ∑ α : Fin 4, ∑ ν : Fin 4, g_pb (z₀ + t • w) α ν * v α * v ν) =
          ∑ α ∈ (Finset.univ : Finset (Fin 4)),
            ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
              fun t => g_pb (z₀ + t • w) α ν * v α * v ν := by
        funext t; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun α _ => HasDerivAt.sum fun ν _ => hterm α ν
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => by ring
  let dΦv_t : ℝ → Vec4 := fun t => fderiv ℝ Φ (z₀ + t • w) v
  have hdΦv_d : HasDerivAt dΦv_t ((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) 0 := by
    have hz0 : z₀ + (0 : ℝ) • w = z₀ := by simp
    have hat : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) z₀) (z₀ + (0 : ℝ) • w) := by
      rw [hz0]; exact hΦ_fderiv_d.hasFDerivAt
    have h1 := hat.comp_hasDerivAt 0 hlin_t
    exact ((ContinuousLinearMap.apply ℝ Vec4 v).hasFDerivAt.comp_hasDerivAt 0 h1)
  have hΦ_lin_d : HasDerivAt (fun t : ℝ => Φ (z₀ + t • w)) (fderiv ℝ Φ z₀ w) 0 := by
    have hz0 : z₀ + (0 : ℝ) • w = z₀ := by simp
    have hΦ_d : DifferentiableAt ℝ Φ z₀ :=
      (hΦ_cd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hat : HasFDerivAt Φ (fderiv ℝ Φ z₀) (z₀ + (0 : ℝ) • w) := by
      rw [hz0]; exact hΦ_d.hasFDerivAt
    exact hat.comp_hasDerivAt 0 hlin_t
  have hF₂_ev : F₂ =ᶠ[𝓝 (0 : ℝ)]
      fun t => (1 / 2 : ℝ) * bilinForm4 (g (Φ (z₀ + t • w))) (dΦv_t t) (dΦv_t t) := by
    have hz0_U : z₀ + (0 : ℝ) • w ∈ U_pb := by simpa using hz₀_mem
    filter_upwards [hlin_t.continuousAt.preimage_mem_nhds (hU_pb.mem_nhds hz0_U)] with t ht
    have hΦ_dt : DifferentiableAt ℝ Φ (z₀ + t • w) :=
      ((hΦ_sm.contDiffAt (hU_pb.mem_nhds ht)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    dsimp [F₂, g_pb, dΦv_t]
    rw [pullbackSym2_4_bilinForm4_eq hΦ_dt]
  have hF₂_rhs : HasDerivAt F₂
      ((1 / 2 : ℝ) * (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
          pderiv4 ρ (fun z => g z β σ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ) +
        bilinForm4 (g x₀) vc ((fderiv ℝ (fderiv ℝ Φ) z₀ w) v)) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hF₂_ev
    unfold bilinForm4
    have hdΦv0 : dΦv_t 0 = vc := by
      dsimp [dΦv_t]; rw [zero_smul, add_zero, hvc_eq]
    have hΦ0 : Φ (z₀ + (0 : ℝ) • w) = x₀ := by dsimp [x₀]; rw [zero_smul, add_zero]
    have hterm : ∀ β σ : Fin 4,
        HasDerivAt (fun t : ℝ => g (Φ (z₀ + t • w)) β σ * dΦv_t t β * dΦv_t t σ)
          ((∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ +
            g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ +
            g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ)) 0 := by
      intro β σ
      have hg_d : DifferentiableAt ℝ (fun z => g z β σ) x₀ :=
        (((hg_sm β σ).contDiffAt (hΩ.mem_nhds hx₀_mem)).of_le (by simp)).differentiableAt
          (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      have hat : HasFDerivAt (fun z => g z β σ) (fderiv ℝ (fun z => g z β σ) x₀)
          (Φ (z₀ + (0 : ℝ) • w)) := by rw [hΦ0]; exact hg_d.hasFDerivAt
      have hg_t : HasDerivAt (fun t : ℝ => g (Φ (z₀ + t • w)) β σ)
          (∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) 0 := by
        have h1 := hat.comp_hasDerivAt 0 hΦ_lin_d
        rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d (fderiv ℝ Φ z₀ w)] at h1
      have hd1 : HasDerivAt (fun t : ℝ => dΦv_t t β) (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) 0 :=
        (vec4_hasDerivAt_iff_coords.mp hdΦv_d) β
      have hd2 : HasDerivAt (fun t : ℝ => dΦv_t t σ) (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ) 0 :=
        (vec4_hasDerivAt_iff_coords.mp hdΦv_d) σ
      have hm := (hg_t.fun_mul hd1).fun_mul hd2
      rw [hΦ0, hdΦv0] at hm
      exact hm.congr_deriv (by ring)
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ β : Fin 4, ∑ σ : Fin 4, g (Φ (z₀ + t • w)) β σ * dΦv_t t β * dΦv_t t σ)
        (∑ β : Fin 4, ∑ σ : Fin 4,
          ((∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ +
            g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ +
            g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ))) 0 := by
      have hfn : (fun t : ℝ =>
          ∑ β : Fin 4, ∑ σ : Fin 4, g (Φ (z₀ + t • w)) β σ * dΦv_t t β * dΦv_t t σ) =
          ∑ β ∈ (Finset.univ : Finset (Fin 4)),
            ∑ σ ∈ (Finset.univ : Finset (Fin 4)),
              fun t => g (Φ (z₀ + t • w)) β σ * dΦv_t t β * dΦv_t t σ := by
        funext t; simp only [Finset.sum_apply]
      rw [hfn]
      exact HasDerivAt.sum fun β _ => HasDerivAt.sum fun σ _ => hterm β σ
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hsym_x₀ : ∀ β σ : Fin 4, g x₀ β σ = g x₀ σ β := by
      intro β σ
      have := congr_fun (congr_fun (hg_lor x₀ hx₀_mem).isSymm σ) β
      simpa [Matrix.transpose_apply] using this
    have hsym_bil :
        (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ) =
        (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [hsym_x₀ σ β]; ring
    have hsplit2 :
        (∑ β : Fin 4, ∑ σ : Fin 4,
          ((∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ +
            g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ +
            g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ))) =
        (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
          pderiv4 ρ (fun z => g z β σ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ) +
        2 * (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ)) := by
      have h1 :
          (∑ β : Fin 4, ∑ σ : Fin 4,
            ((∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ +
              g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ +
              g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ))) =
          (∑ β : Fin 4, ∑ σ : Fin 4,
            (∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ) +
          (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) β) * vc σ) +
          (∑ β : Fin 4, ∑ σ : Fin 4, g x₀ β σ * vc β * (((fderiv ℝ (fderiv ℝ Φ) z₀ w) v) σ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [h1, hsym_bil]
      have h2 :
          (∑ β : Fin 4, ∑ σ : Fin 4,
            (∑ ρ : Fin 4, (fderiv ℝ Φ z₀ w) ρ * pderiv4 ρ (fun z => g z β σ) x₀) * vc β * vc σ) =
          (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            pderiv4 ρ (fun z => g z β σ) x₀ * vc β * vc σ * (fderiv ℝ Φ z₀ w) ρ) := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => by ring
      rw [h2]; ring
    rw [hsplit2]; ring
  -- Symmetry of second Fréchet derivative `(fderiv ℝ (fderiv ℝ Φ) z₀ v) w = (fderiv ℝ (fderiv ℝ Φ) z₀ w) v`
  have hsymm_d2 : (fderiv ℝ (fderiv ℝ Φ) z₀ v) w = (fderiv ℝ (fderiv ℝ Φ) z₀ w) v :=
    (hΦ_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).isSymmSndFDerivAt (by simp) v w
  have heq1 := hF₁_lhs.unique hF₁_rhs
  have heq2 := hF₂_lhs.unique hF₂_rhs
  rw [hsymm_d2] at heq1
  have hlhs_cov := bilinForm4_covAccelVec4_eq hpb_symm hpb_det v a w
  have hrhs_cov := bilinForm4_covAccelVec4_eq (hg_lor x₀ hx₀_mem).isSymm
    (ne_of_lt (hg_lor x₀ hx₀_mem).det_neg) vc ac (fderiv ℝ Φ z₀ w)
  change bilinForm4 (g_pb z₀) (covAccelVec4 g_pb z₀ v a) w =
    bilinForm4 (g x₀) (covAccelVec4 g x₀ vc ac) (fderiv ℝ Φ z₀ w)
  rw [hlhs_cov, hrhs_cov]
  linarith [heq1, heq2]

/-! ### 2A2. Asymptotic End Diffeomorphism, Metric/Inverse/Christoffel Bounds & Radial Convexity -/

lemma vec3_coord_sq_le_norm_sq (u : Vec3) (i : Fin 3) : (u i) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hsum : ‖u‖ ^ 2 = ∑ j : Fin 3, (u j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hsum]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)

lemma vec3_abs_coord_le_norm (u : Vec3) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have h := Real.sqrt_le_sqrt (vec3_coord_sq_le_norm_sq u i)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg u)] at h

lemma vec3_sum_coord_sq (u : Vec3) : (∑ j : Fin 3, (u j) ^ 2) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

lemma minkowskiMat4_mul_self : minkowskiMat4 * minkowskiMat4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiMat4, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Max-row bound `|M⁻¹ σ ρ| ≤ 2` for any `4 × 4` invertible matrix within `1 / 1000` entrywise
of `minkowskiMat4 = diag(-1, 1, 1, 1)`. -/
lemma inv_entry_abs_le_two_of_close_minkowski4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hdet : M.det ≠ 0)
    (hclose : ∀ μ ν : Fin 4, |M μ ν - minkowskiMat4 μ ν| ≤ 1 / 1000)
    (σ ρ : Fin 4) :
    |M⁻¹ σ ρ| ≤ 2 := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨σ₀, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun τ => |M⁻¹ τ ρ|)
      Finset.univ_nonempty
  have hmul : ∑ τ : Fin 4, M σ₀ τ * M⁻¹ τ ρ = (1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ := by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv M hu) σ₀) ρ
    simpa [Matrix.mul_apply] using this
  have hη_diag : ∑ τ : Fin 4, minkowskiMat4 σ₀ τ * M⁻¹ τ ρ =
      minkowskiMat4 σ₀ σ₀ * M⁻¹ σ₀ ρ := by
    fin_cases σ₀ <;>
      simp [minkowskiMat4, Matrix.diagonal_apply]
  have hη_abs : |minkowskiMat4 σ₀ σ₀| = 1 := by
    fin_cases σ₀ <;> simp [minkowskiMat4]
  have hsplit : minkowskiMat4 σ₀ σ₀ * M⁻¹ σ₀ ρ =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ -
        ∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ := by
    have h1 : (∑ τ : Fin 4, M σ₀ τ * M⁻¹ τ ρ) =
        (∑ τ : Fin 4, minkowskiMat4 σ₀ τ * M⁻¹ τ ρ) +
        (∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => by ring
    linarith
  have hone_le : |(1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ| ≤ 1 := by
    by_cases h : σ₀ = ρ <;> simp [Matrix.one_apply, h]
  have hdiff_le :
      |∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ| ≤
        (4 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| := by
    calc |∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ|
        ≤ ∑ τ : Fin 4, |(M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ : Fin 4, |M σ₀ τ - minkowskiMat4 σ₀ τ| * |M⁻¹ τ ρ| := by
          refine Finset.sum_congr rfl fun τ _ => abs_mul _ _
      _ ≤ ∑ _τ : Fin 4, (1 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| := by
          refine Finset.sum_le_sum fun τ _ =>
            mul_le_mul (hclose σ₀ τ) (hmax τ (Finset.mem_univ τ))
              (abs_nonneg _) (by norm_num)
      _ = (4 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| := by simp; ring
  have hbd0 : |M⁻¹ σ₀ ρ| ≤ 1 + (4 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| := by
    have h1 : |M⁻¹ σ₀ ρ| =
        |(1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ -
          ∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ| := by
      calc |M⁻¹ σ₀ ρ| = |minkowskiMat4 σ₀ σ₀| * |M⁻¹ σ₀ ρ| := by rw [hη_abs, one_mul]
        _ = |minkowskiMat4 σ₀ σ₀ * M⁻¹ σ₀ ρ| := (abs_mul _ _).symm
        _ = _ := by rw [hsplit]
    have h2 :
        |(1 : Matrix (Fin 4) (Fin 4) ℝ) σ₀ ρ -
          ∑ τ : Fin 4, (M σ₀ τ - minkowskiMat4 σ₀ τ) * M⁻¹ τ ρ| ≤
        1 + (4 / 1000 : ℝ) * |M⁻¹ σ₀ ρ| :=
      (abs_sub _ _).trans (add_le_add hone_le hdiff_le)
    linarith
  have hle_max : |M⁻¹ σ ρ| ≤ |M⁻¹ σ₀ ρ| := hmax σ (Finset.mem_univ σ)
  linarith

namespace SmoothStationaryVacuumDOC4

variable (S : SmoothStationaryVacuumDOC4)

/-- Lifted 4D stationary end chart `Φ̂_end(t, y) = (t + τ_end(y), Φ_end(y))`. -/
def endMap4 : Vec4 → Vec4 :=
  stationaryEndMap4 S.τ_end S.Φ_end

/-- Inverse 4D stationary end chart `Φ̂_end⁻¹(x) = (x₀ - τ_end(Φ_end⁻¹(π x)), Φ_end⁻¹(π x))`. -/
def endMap4Inv (x : Vec4) : Vec4 :=
  spacetimePoint4 (x 0 - S.τ_end (S.Φ_end_inv (spatialProj4 x)))
    (S.Φ_end_inv (spatialProj4 x))

/-- Pulled-back metric `g_end = Φ̂_end^* g` on `ℝ × exteriorBall3 S.R_end`. -/
def g_end : Sym2Field4 :=
  pullbackSym2_4 S.endMap4 S.g

/-- Far wave-zone radius threshold `R_asymp = max (2 * R_end + 2) (4000 * (C_af + 1))`. -/
def asympRadius : ℝ :=
  max (2 * S.R_end + 2) (4000 * (S.C_af + 1))

lemma asympRadius_gt_R_end : S.R_end < S.asympRadius := by
  have h1 : 2 * S.R_end + 2 ≤ S.asympRadius := le_max_left _ _
  have h2 := S.R_end_pos
  linarith

lemma asympRadius_pos : 0 < S.asympRadius :=
  lt_trans S.R_end_pos S.asympRadius_gt_R_end

lemma spatialProj4_endMap4 (z : Vec4) :
    spatialProj4 (S.endMap4 z) = S.Φ_end (spatialProj4 z) := by
  dsimp [endMap4, stationaryEndMap4]
  exact spatialProj4_spacetimePoint4_e4 _ _

lemma zero_coord_endMap4 (z : Vec4) :
    S.endMap4 z 0 = z 0 + S.τ_end (spatialProj4 z) := rfl

lemma endMap4_stationaryFlow (s : ℝ) (z : Vec4) :
    S.endMap4 (stationaryFlow4 s z) = stationaryFlow4 s (S.endMap4 z) := by
  ext μ
  cases μ using Fin.cases with
  | zero =>
    rw [zero_coord_endMap4, spatialProj4_stationaryFlow4_e4]
    change (z 0 + s * (basisVec4 0 : Vec4) 0) + S.τ_end (spatialProj4 z) =
      S.endMap4 z 0 + s * (basisVec4 0 : Vec4) 0
    rw [zero_coord_endMap4, basisVec4_coord_ite]
    simp only [↓reduceIte, mul_one]; ring
  | succ i =>
    have h1 : S.endMap4 (stationaryFlow4 s z) i.succ =
        S.Φ_end (spatialProj4 (stationaryFlow4 s z)) i := by
      dsimp [endMap4, stationaryEndMap4]
    have h2 : (stationaryFlow4 s (S.endMap4 z)) i.succ = S.endMap4 z i.succ := by
      change S.endMap4 z i.succ + s * (basisVec4 0 : Vec4) i.succ = S.endMap4 z i.succ
      rw [basisVec4_coord_ite]; simp
    have h3 : S.endMap4 z i.succ = S.Φ_end (spatialProj4 z) i := by
      dsimp [endMap4, stationaryEndMap4]
    rw [h1, spatialProj4_stationaryFlow4_e4, h2, h3]

lemma endMap4_spacetimePoint4_eq_flow (t : ℝ) (y : Vec3) :
    S.endMap4 (spacetimePoint4 t y) = stationaryFlow4 t (S.endMap4 (spacetimePoint4 0 y)) := by
  rw [← S.endMap4_stationaryFlow t (spacetimePoint4 0 y), stationaryFlow4_spacetimePoint4_e4,
      zero_add]

lemma endMap4_maps :
    MapsTo S.endMap4 (stationaryCylinder4 (exteriorBall3 S.R_end))
      (stationaryCylinder4 S.Q_end) := by
  intro z hz
  change spatialProj4 (S.endMap4 z) ∈ S.Q_end
  rw [S.spatialProj4_endMap4]
  exact S.Φ_end_maps hz

lemma endMap4_maps_exterior :
    MapsTo S.endMap4 (stationaryCylinder4 (exteriorBall3 S.R_end)) S.exteriorDomain :=
  fun _ hz => S.Q_end_sub_Q (S.endMap4_maps hz)

lemma endMap4Inv_maps :
    MapsTo S.endMap4Inv (stationaryCylinder4 S.Q_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  intro x hx
  change spatialProj4 (S.endMap4Inv x) ∈ exteriorBall3 S.R_end
  dsimp [endMap4Inv]
  rw [spatialProj4_spacetimePoint4_e4]
  exact S.Φ_end_inv_maps hx

lemma endMap4_left_inv {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    S.endMap4Inv (S.endMap4 z) = z := by
  dsimp [endMap4Inv]
  rw [S.spatialProj4_endMap4, S.zero_coord_endMap4, S.Φ_end_left_inv (spatialProj4 z) hz]
  have hsub : z 0 + S.τ_end (spatialProj4 z) - S.τ_end (spatialProj4 z) = z 0 := by ring
  rw [hsub]
  exact spacetimePoint4_spatialProj4_e4 z

lemma endMap4_right_inv {x : Vec4}
    (hx : x ∈ stationaryCylinder4 S.Q_end) :
    S.endMap4 (S.endMap4Inv x) = x := by
  have ht : (S.endMap4Inv x) 0 = x 0 - S.τ_end (S.Φ_end_inv (spatialProj4 x)) := rfl
  have hsp : spatialProj4 (S.endMap4Inv x) = S.Φ_end_inv (spatialProj4 x) := by
    dsimp [endMap4Inv]; exact spatialProj4_spacetimePoint4_e4 _ _
  change spacetimePoint4 ((S.endMap4Inv x) 0 + S.τ_end (spatialProj4 (S.endMap4Inv x)))
      (S.Φ_end (spatialProj4 (S.endMap4Inv x))) = x
  rw [ht, hsp, S.Φ_end_right_inv (spatialProj4 x) hx]
  have hadd : x 0 - S.τ_end (S.Φ_end_inv (spatialProj4 x)) +
      S.τ_end (S.Φ_end_inv (spatialProj4 x)) = x 0 := by ring
  rw [hadd]
  exact spacetimePoint4_spatialProj4_e4 x

lemma contDiffOn_endMap4 :
    ContDiffOn ℝ (⊤ : ℕ∞) S.endMap4 (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  have hsp : MapsTo spatialProj4 (stationaryCylinder4 (exteriorBall3 S.R_end))
      (exteriorBall3 S.R_end) := fun _ hz => hz
  have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 0 + S.τ_end (spatialProj4 z))
      (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    (vec4CoordCLM 0).contDiff.contDiffOn.add
      (S.τ_end_smooth.comp contDiff_spatialProj4_e4.contDiffOn hsp)
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => S.Φ_end (spatialProj4 z))
      (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    S.Φ_end_smooth.comp contDiff_spatialProj4_e4.contDiffOn hsp
  exact contDiff_spacetimePoint4_e4.comp_contDiffOn (hτ.prodMk hΦ)

lemma contDiffOn_endMap4Inv :
    ContDiffOn ℝ (⊤ : ℕ∞) S.endMap4Inv (stationaryCylinder4 S.Q_end) := by
  have hsp : MapsTo spatialProj4 (stationaryCylinder4 S.Q_end) S.Q_end := fun _ hx => hx
  have hΦi : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => S.Φ_end_inv (spatialProj4 x))
      (stationaryCylinder4 S.Q_end) :=
    S.Φ_end_inv_smooth.comp contDiff_spatialProj4_e4.contDiffOn hsp
  have hΦi_maps : MapsTo (fun x : Vec4 => S.Φ_end_inv (spatialProj4 x))
      (stationaryCylinder4 S.Q_end) (exteriorBall3 S.R_end) :=
    fun _ hx => S.Φ_end_inv_maps hx
  have hτ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => x 0 - S.τ_end (S.Φ_end_inv (spatialProj4 x)))
      (stationaryCylinder4 S.Q_end) :=
    (vec4CoordCLM 0).contDiff.contDiffOn.sub (S.τ_end_smooth.comp hΦi hΦi_maps)
  exact contDiff_spacetimePoint4_e4.comp_contDiffOn (hτ.prodMk hΦi)

lemma fderiv_vec4_coord_eq_jacobianMat4 {f : Vec4 → Vec4} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (u : Vec4) (μ : Fin 4) :
    (fderiv ℝ f z u) μ = ∑ τ : Fin 4, jacobianMat4 f z μ τ * u τ := by
  have hμ : DifferentiableAt ℝ (fun y : Vec4 => f y μ) z :=
    (vec4CoordCLM μ).differentiableAt.comp z hf
  have hc : fderiv ℝ (fun y : Vec4 => f y μ) z u = (fderiv ℝ f z u) μ := by
    change fderiv ℝ ((vec4CoordCLM μ) ∘ f) z u = _
    rw [fderiv_comp z (vec4CoordCLM μ).differentiableAt hf, ContinuousLinearMap.fderiv]
    rfl
  rw [← hc, fderiv_apply_eq_sum_pderiv4_qh hμ u]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold jacobianMat4
  ring

lemma jacobianMat4_endMap4_det_ne_zero {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    (jacobianMat4 S.endMap4 z).det ≠ 0 := by
  have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hV_open : IsOpen (stationaryCylinder4 S.Q_end) :=
    isOpen_stationaryCylinder4_e4 S.Q_end_open
  have hd1 : DifferentiableAt ℝ S.endMap4 z :=
    ((S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt
      (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hd2 : DifferentiableAt ℝ S.endMap4Inv (S.endMap4 z) :=
    ((S.contDiffOn_endMap4Inv.contDiffAt
      (hV_open.mem_nhds (S.endMap4_maps hz))).of_le (by simp)).differentiableAt
      (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hev : (S.endMap4Inv ∘ S.endMap4) =ᶠ[𝓝 z] (fun w : Vec4 => w) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact S.endMap4_left_inv hw
  have hfd_comp : (fderiv ℝ S.endMap4Inv (S.endMap4 z)).comp (fderiv ℝ S.endMap4 z) =
      ContinuousLinearMap.id ℝ Vec4 := by
    rw [← fderiv_comp z hd2 hd1, hev.fderiv_eq, fderiv_fun_id]
  let A := jacobianMat4 S.endMap4Inv (S.endMap4 z)
  let B := jacobianMat4 S.endMap4 z
  have hAB : A * B = 1 := by
    ext μ ν
    have h1 := congr_arg (fun T : Vec4 →L[ℝ] Vec4 => (T (basisVec4 ν)) μ) hfd_comp
    dsimp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [fderiv_vec4_coord_eq_jacobianMat4 hd2 _ μ] at h1
    have h2 : ∑ σ : Fin 4, A μ σ * (fderiv ℝ S.endMap4 z (basisVec4 ν)) σ =
        ∑ σ : Fin 4, A μ σ * B σ ν := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [fderiv_vec4_coord_eq_jacobianMat4 hd1 (basisVec4 ν) σ]
      have hb : ∑ τ : Fin 4, B σ τ * basisVec4 ν τ = B σ ν := by
        simp [basisVec4_coord_ite]
      rw [hb]
    rw [h2] at h1
    rw [Matrix.mul_apply, h1, basisVec4_coord_ite, Matrix.one_apply]
  intro hdet0
  have hd := congr_arg Matrix.det hAB
  rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_one] at hd
  exact zero_ne_one hd

lemma g_end_isSymm {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    (S.g_end z).IsSymm := by
  ext μ ν
  dsimp [g_end, pullbackSym2_4]
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  have hx : S.endMap4 z ∈ S.exteriorDomain := S.endMap4_maps_exterior hz
  have hgs : ∀ σ τ : Fin 4, S.g (S.endMap4 z) σ τ = S.g (S.endMap4 z) τ σ := by
    intro σ τ
    have := congr_fun (congr_fun (S.vacuum.lorentzian _ hx).isSymm τ) σ
    simpa [Matrix.transpose_apply] using this
  calc (∑ τ : Fin 4,
          (∑ σ : Fin 4, jacobianMat4 S.endMap4 z σ ν * S.g (S.endMap4 z) σ τ) *
            jacobianMat4 S.endMap4 z τ μ)
      = ∑ τ : Fin 4, ∑ σ : Fin 4,
          jacobianMat4 S.endMap4 z τ μ * S.g (S.endMap4 z) τ σ * jacobianMat4 S.endMap4 z σ ν := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by rw [hgs σ τ]; ring
    _ = ∑ σ : Fin 4, ∑ τ : Fin 4,
          jacobianMat4 S.endMap4 z τ μ * S.g (S.endMap4 z) τ σ * jacobianMat4 S.endMap4 z σ ν :=
          Finset.sum_comm
    _ = ∑ σ : Fin 4,
          (∑ τ : Fin 4, jacobianMat4 S.endMap4 z τ μ * S.g (S.endMap4 z) τ σ) *
            jacobianMat4 S.endMap4 z σ ν := by
          refine Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]

lemma g_end_det_ne_zero {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    (S.g_end z).det ≠ 0 := by
  dsimp [g_end, pullbackSym2_4]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hx : S.endMap4 z ∈ S.exteriorDomain := S.endMap4_maps_exterior hz
  have hJ := S.jacobianMat4_endMap4_det_ne_zero hz
  exact mul_ne_zero
    (mul_ne_zero hJ (ne_of_lt (S.vacuum.lorentzian _ hx).det_neg)) hJ

lemma contDiffOn_g_end (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g_end z μ ν)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hjac : ∀ m a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 S.endMap4 z m a)
        (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
    intro m a
    unfold jacobianMat4 pderiv4
    have hm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.endMap4 z m)
        (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      (vec4CoordCLM m).contDiff.comp_contDiffOn S.contDiffOn_endMap4
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 a)).contDiff.comp_contDiffOn
      (hm.fderiv_of_isOpen hU_open (by simp))
  dsimp [g_end, pullbackSym2_4]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine ContDiffOn.sum fun τ _ => ContDiffOn.mul ?_ (hjac τ ν)
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul (hjac σ μ) ?_
  exact (S.vacuum.smooth σ τ).comp S.contDiffOn_endMap4 S.endMap4_maps_exterior

lemma g_exterior_stationaryFlow_eq {x : Vec4} (hx : x ∈ S.exteriorDomain) (τ : ℝ) :
    S.g (stationaryFlow4 τ x) = S.g x := by
  have hq : spatialProj4 x ∈ S.Q := hx
  have h1 := S.g_spacetimePoint4_eq hq (x 0 + τ)
  have h2 := S.g_spacetimePoint4_eq hq (x 0)
  have hpt1 : stationaryFlow4 τ x = spacetimePoint4 (x 0 + τ) (spatialProj4 x) := by
    have hfl := stationaryFlow4_spacetimePoint4_e4 τ (x 0) (spatialProj4 x)
    rwa [spacetimePoint4_spatialProj4_e4 x] at hfl
  rw [hpt1, h1, ← h2, spacetimePoint4_spatialProj4_e4 x]

lemma g_end_stationaryFlow_eq (s : ℝ) {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    S.g_end (stationaryFlow4 s z) = S.g_end z := by
  have hjac_shift : jacobianMat4 S.endMap4 (stationaryFlow4 s z) = jacobianMat4 S.endMap4 z := by
    ext m a
    unfold jacobianMat4 pderiv4
    have hfn : (fun w : Vec4 => S.endMap4 w m) ∘ (fun w : Vec4 => stationaryFlow4 s w) =
        fun w : Vec4 => S.endMap4 w m + s * (basisVec4 0 : Vec4) m := by
      funext w
      change S.endMap4 (stationaryFlow4 s w) m = _
      rw [S.endMap4_stationaryFlow]
      rfl
    have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    have hsz : stationaryFlow4 s z ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
      change spatialProj4 (stationaryFlow4 s z) ∈ exteriorBall3 S.R_end
      rwa [spatialProj4_stationaryFlow4_e4]
    have hd_sz : DifferentiableAt ℝ (fun w : Vec4 => S.endMap4 w m) (stationaryFlow4 s z) :=
      ((((vec4CoordCLM m).contDiff.comp_contDiffOn S.contDiffOn_endMap4).contDiffAt
        (hU_open.mem_nhds hsz)).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hd_z : DifferentiableAt ℝ (fun w : Vec4 => S.endMap4 w m) z :=
      ((((vec4CoordCLM m).contDiff.comp_contDiffOn S.contDiffOn_endMap4).contDiffAt
        (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hfl_fderiv : HasFDerivAt (fun w : Vec4 => stationaryFlow4 s w)
        (ContinuousLinearMap.id ℝ Vec4) z := by
      simpa [stationaryFlow4] using (hasFDerivAt_id z).add_const (s • basisVec4 0)
    have h1 := (hd_sz.hasFDerivAt.comp z hfl_fderiv).fderiv
    rw [ContinuousLinearMap.comp_id, hfn] at h1
    have h2 : fderiv ℝ (fun w : Vec4 => S.endMap4 w m + s * (basisVec4 0 : Vec4) m) z =
        fderiv ℝ (fun w : Vec4 => S.endMap4 w m) z :=
      (hd_z.hasFDerivAt.add_const _).fderiv
    rw [h2] at h1
    exact congr_arg (fun L : Vec4 →L[ℝ] ℝ => L (basisVec4 a)) h1.symm
  have hg_shift : S.g (S.endMap4 (stationaryFlow4 s z)) = S.g (S.endMap4 z) := by
    rw [S.endMap4_stationaryFlow]
    exact S.g_exterior_stationaryFlow_eq (S.endMap4_maps_exterior hz) s
  dsimp [g_end, pullbackSym2_4]
  rw [hjac_shift, hg_shift]

lemma pderiv4_zero_g_end {z : Vec4}
    (hz : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) (μ ν : Fin 4) :
    pderiv4 0 (fun w => S.g_end w μ ν) z = 0 := by
  have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hd : DifferentiableAt ℝ (fun w => S.g_end w μ ν) z :=
    (((S.contDiffOn_g_end μ ν).contDiffAt (hU_open.mem_nhds hz)).of_le
      (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hlin : HasDerivAt (fun s : ℝ => stationaryFlow4 s z) (basisVec4 0) 0 := by
    refine vec4_hasDerivAt_iff_coords.mpr fun σ => ?_
    simpa [stationaryFlow4] using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 σ)).const_add (z σ)
  have hz0 : stationaryFlow4 0 z = z := by simp [stationaryFlow4]
  have hat : HasFDerivAt (fun w => S.g_end w μ ν)
      (fderiv ℝ (fun w => S.g_end w μ ν) z) (stationaryFlow4 0 z) := by
    rw [hz0]; exact hd.hasFDerivAt
  have hcomp := hat.comp_hasDerivAt 0 hlin
  have hconst : ((fun w => S.g_end w μ ν) ∘ fun s : ℝ => stationaryFlow4 s z) =
      fun _ => S.g_end z μ ν := by
    funext s; exact congr_fun (congr_fun (S.g_end_stationaryFlow_eq s hz) μ) ν
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (S.g_end z μ ν))

/-- Far-zone metric, inverse-metric, and Christoffel bounds on `{z | R / 2 < ‖spatialProj4 z‖}`
for `R ≥ S.asympRadius`. -/
lemma g_end_far_bounds {R : ℝ} (hR : S.asympRadius ≤ R) {z : Vec4}
    (hz : R / 2 < ‖spatialProj4 z‖) :
    let r := ‖spatialProj4 z‖
    z ∈ stationaryCylinder4 (exteriorBall3 S.R_end) ∧
    (∀ μ ν : Fin 4, |S.g_end z μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000) ∧
    (∀ σ ρ : Fin 4, |(S.g_end z)⁻¹ σ ρ| ≤ 2) ∧
    (∀ σ α ν : Fin 4, |christoffel4 S.g_end z σ α ν| ≤ 12 * S.C_af / r ^ 2) := by
  intro r
  have hR_end2 : 2 * S.R_end + 2 ≤ R := (le_max_left _ _).trans hR
  have hR_caf : 4000 * (S.C_af + 1) ≤ R := (le_max_right _ _).trans hR
  have hr_gt_half : R / 2 < r := hz
  have hCaf_pos := S.C_af_pos
  have hr_gt_end : S.R_end < r := by linarith
  have hz_mem : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := hr_gt_end
  have hr_pos : 0 < r := lt_trans S.R_end_pos hr_gt_end
  have hr_ge_2000 : 2000 * S.C_af < r := by linarith
  obtain ⟨hdec0, hdec1, _⟩ := S.asymptotic_flatness_decay z hz_mem
  have hclose2000 : ∀ μ ν : Fin 4, |S.g_end z μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000 := by
    intro μ ν
    calc |S.g_end z μ ν - minkowskiMat4 μ ν|
        ≤ S.C_af / r := hdec0 μ ν
      _ ≤ 1 / 2000 := by
          rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2000)]
          linarith
  have hclose1000 : ∀ μ ν : Fin 4, |S.g_end z μ ν - minkowskiMat4 μ ν| ≤ 1 / 1000 :=
    fun μ ν => (hclose2000 μ ν).trans (by norm_num)
  have hinv : ∀ σ ρ : Fin 4, |(S.g_end z)⁻¹ σ ρ| ≤ 2 :=
    inv_entry_abs_le_two_of_close_minkowski4 (S.g_end_det_ne_zero hz_mem) hclose1000
  have hpderiv_bd : ∀ (α μ ν : Fin 4),
      |pderiv4 α (fun w => S.g_end w μ ν) z| ≤ S.C_af / r ^ 2 := by
    intro α μ ν
    cases α using Fin.cases with
    | zero =>
      rw [S.pderiv4_zero_g_end hz_mem μ ν, abs_zero]
      exact div_nonneg hCaf_pos.le (sq_nonneg r)
    | succ k =>
      exact hdec1 k μ ν
  have hchr : ∀ σ α ν : Fin 4, |christoffel4 S.g_end z σ α ν| ≤ 12 * S.C_af / r ^ 2 := by
    intro σ α ν
    unfold christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
    rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hsum_bd :
        |∑ ρ : Fin 4, (S.g_end z)⁻¹ σ ρ *
          (pderiv4 α (fun z0 => S.g_end z0 ν ρ) z +
           pderiv4 ν (fun z0 => S.g_end z0 α ρ) z -
           pderiv4 ρ (fun z0 => S.g_end z0 α ν) z)| ≤
          ∑ _ρ : Fin 4, 2 * (3 * (S.C_af / r ^ 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
      rw [abs_mul]
      refine mul_le_mul (hinv σ ρ) ?_ (abs_nonneg _) (by norm_num)
      have h1 := hpderiv_bd α ν ρ
      have h2 := hpderiv_bd ν α ρ
      have h3 := hpderiv_bd ρ α ν
      have htri1 :
          |pderiv4 α (fun z0 => S.g_end z0 ν ρ) z +
            pderiv4 ν (fun z0 => S.g_end z0 α ρ) z -
            pderiv4 ρ (fun z0 => S.g_end z0 α ν) z| ≤
          |pderiv4 α (fun z0 => S.g_end z0 ν ρ) z| +
            |pderiv4 ν (fun z0 => S.g_end z0 α ρ) z| +
            |pderiv4 ρ (fun z0 => S.g_end z0 α ν) z| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsimp : (1 / 2 : ℝ) * (∑ _ρ : Fin 4, 2 * (3 * (S.C_af / r ^ 2))) =
        12 * S.C_af / r ^ 2 := by
      simp; ring
    exact hm.trans_eq hsimp
  exact ⟨hz_mem, hclose2000, hinv, hchr⟩

/-- Exact linear stationary shift `S.ϑ (stationaryFlow4 τ x) = S.ϑ x + τ` on `S.exteriorDomain`. -/
lemma temporal_stationaryFlow_eq {x : Vec4} (hx : x ∈ S.exteriorDomain) (τ : ℝ) :
    S.ϑ (stationaryFlow4 τ x) = S.ϑ x + τ := by
  let φ : ℝ → ℝ := fun s => S.ϑ (stationaryFlow4 s x) - s
  have hφ_hd : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hsx : stationaryFlow4 s x ∈ S.exteriorDomain := by
      change spatialProj4 (stationaryFlow4 s x) ∈ S.Q
      rwa [spatialProj4_stationaryFlow4_e4]
    have hϑ_d : DifferentiableAt ℝ S.ϑ (stationaryFlow4 s x) :=
      ((S.ϑ_smooth.contDiffAt (S.isOpen_exteriorDomain.mem_nhds hsx)).of_le
        (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hfl_hd : HasDerivAt (fun u : ℝ => stationaryFlow4 u x) (basisVec4 0) s := by
      refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
      simpa [stationaryFlow4] using
        ((hasDerivAt_id s).mul_const (basisVec4 0 μ)).const_add (x μ)
    have hc := hϑ_d.hasFDerivAt.comp_hasDerivAt s hfl_hd
    rw [← dirDeriv4_eq_fderiv_apply (basisVec4 0)] at hc
    have hrate : dirDeriv4 S.ϑ (stationaryFlow4 s x) (basisVec4 0) = 1 :=
      S.ϑ_stationary_rate (stationaryFlow4 s x) hsx
    rw [hrate] at hc
    exact (hc.sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun s _ => (hφ_hd s).differentiableAt.differentiableWithinAt)
    (fun s _ => (hφ_hd s).deriv) (mem_univ τ) (mem_univ 0)
  dsimp [φ] at hconst
  have hz0 : stationaryFlow4 0 x = x := by simp [stationaryFlow4]
  rw [hz0, sub_zero] at hconst
  linarith

lemma dirDeriv4_temporal_stationaryFlow_eq {x : Vec4} (hx : x ∈ S.exteriorDomain)
    (τ : ℝ) (u : Vec4) :
    dirDeriv4 S.ϑ (stationaryFlow4 τ x) u = dirDeriv4 S.ϑ x u := by
  have hτx : stationaryFlow4 τ x ∈ S.exteriorDomain := by
    change spatialProj4 (stationaryFlow4 τ x) ∈ S.Q
    rwa [spatialProj4_stationaryFlow4_e4]
  have hd_x : DifferentiableAt ℝ S.ϑ x :=
    ((S.ϑ_smooth.contDiffAt (S.isOpen_exteriorDomain.mem_nhds hx)).of_le
      (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hd_τx : DifferentiableAt ℝ S.ϑ (stationaryFlow4 τ x) :=
    ((S.ϑ_smooth.contDiffAt (S.isOpen_exteriorDomain.mem_nhds hτx)).of_le
      (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  rw [dirDeriv4_eq_fderiv_apply u, dirDeriv4_eq_fderiv_apply u]
  have hev : (fun y : Vec4 => S.ϑ (stationaryFlow4 τ y)) =ᶠ[𝓝 x] (fun y : Vec4 => S.ϑ y + τ) := by
    filter_upwards [S.isOpen_exteriorDomain.mem_nhds hx] with y hy
    exact S.temporal_stationaryFlow_eq hy τ
  have hfl : HasFDerivAt (fun y : Vec4 => stationaryFlow4 τ y)
      (ContinuousLinearMap.id ℝ Vec4) x := by
    simpa [stationaryFlow4] using (hasFDerivAt_id x).add_const (τ • basisVec4 0)
  have h1 := (hd_τx.hasFDerivAt.comp x hfl).fderiv
  rw [ContinuousLinearMap.comp_id] at h1
  have h2 : fderiv ℝ (S.ϑ ∘ stationaryFlow4 τ) x = fderiv ℝ S.ϑ x := by
    change fderiv ℝ (fun y : Vec4 => S.ϑ (stationaryFlow4 τ y)) x = fderiv ℝ S.ϑ x
    rw [hev.fderiv_eq]
    exact (hd_x.hasFDerivAt.add_const τ).fderiv
  exact congr_arg (fun L : Vec4 →L[ℝ] ℝ => L u) (h1.symm.trans h2)

lemma isFutureCausalPieceOn4_stationaryFlow (τ : ℝ) {a b : ℝ} {c : ℝ → Vec4}
    (hc : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain a b c) :
    IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain a b (fun s => stationaryFlow4 τ (c s)) := by
  rcases hc with ⟨hab, hmaps, hsm, hcone⟩
  have hfl_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => stationaryFlow4 τ x) :=
    contDiff_id.add contDiff_const
  refine ⟨hab, ?_, ?_, ?_⟩
  · intro s hs
    change spatialProj4 (stationaryFlow4 τ (c s)) ∈ S.Q
    rw [spatialProj4_stationaryFlow4_e4]
    exact hmaps hs
  · intro s hs
    exact hfl_sm.contDiffAt.comp s (hsm s hs)
  · intro s hs
    have hd : DifferentiableAt ℝ c s :=
      ((hsm s hs).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hfl_fderiv : HasFDerivAt (fun x : Vec4 => stationaryFlow4 τ x)
        (ContinuousLinearMap.id ℝ Vec4) (c s) := by
      simpa [stationaryFlow4] using (hasFDerivAt_id (c s)).add_const (τ • basisVec4 0)
    have hder : deriv (fun u => stationaryFlow4 τ (c u)) s = deriv c s :=
      (hfl_fderiv.comp_hasDerivAt s hd.hasDerivAt).deriv
    rw [hder, S.g_exterior_stationaryFlow_eq (hmaps hs) τ,
        S.dirDeriv4_temporal_stationaryFlow_eq (hmaps hs) τ]
    exact hcone s hs

lemma causalIn4_stationaryFlow (τ : ℝ) {p q : Vec4}
    (hpq : CausalIn4 S.g S.ϑ S.exteriorDomain p q) :
    CausalIn4 S.g S.ϑ S.exteriorDomain (stationaryFlow4 τ p) (stationaryFlow4 τ q) := by
  rcases hpq with ⟨hp, hq, hrel⟩
  have hshift_mem : ∀ x ∈ S.exteriorDomain, stationaryFlow4 τ x ∈ S.exteriorDomain := by
    intro x hx
    change spatialProj4 (stationaryFlow4 τ x) ∈ S.Q
    rwa [spatialProj4_stationaryFlow4_e4]
  refine ⟨hshift_mem p hp, hshift_mem q hq, ?_⟩
  clear hp hq
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y w _ hyw ih =>
    rcases hyw with ⟨a, b, c, hpc, hca, hcb⟩
    refine Relation.ReflTransGen.tail ih ⟨a, b, fun s => stationaryFlow4 τ (c s),
      S.isFutureCausalPieceOn4_stationaryFlow τ hpc, ?_, ?_⟩
    · dsimp; rw [hca]
    · dsimp; rw [hcb]

/-- Same-cone orientation criterion: at `x ∈ S.exteriorDomain`, if `T₀` is future-directed timelike
(`quadForm4 (S.g x) T₀ < 0` and `0 < dirDeriv4 S.ϑ x T₀`) and `v` is causal
(`quadForm4 (S.g x) v ≤ 0`, `v ≠ 0`) with `bilinForm4 (S.g x) T₀ v < 0`, then
`0 < dirDeriv4 S.ϑ x v`. -/
lemma dirDeriv4_temporal_pos_of_causal_pair_neg {x : Vec4} (hx : x ∈ S.exteriorDomain)
    {T₀ v : Vec4} (hT₀_tl : quadForm4 (S.g x) T₀ < 0) (hT₀_fut : 0 < dirDeriv4 S.ϑ x T₀)
    (hv_caus : quadForm4 (S.g x) v ≤ 0) (hv_ne : v ≠ 0)
    (hpair : bilinForm4 (S.g x) T₀ v < 0) :
    0 < dirDeriv4 S.ϑ x v := by
  have hE := S.isOpen_exteriorDomain
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) S.exteriorDomain :=
    fun μ ν => S.vacuum.smooth μ ν
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun y hy => S.vacuum.lorentzian y hy
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T := coreTimeOrientation4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
  let xU : OpenSpacetime4 S.exteriorDomain hE := ⟨x, hx⟩
  have hT₀_fc : G.FutureCausalAt (T.field xU) T₀ :=
    ((futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
      S.ϑ_timelike_gradient xU T₀).mpr ⟨hT₀_tl.le, hT₀_fut⟩).1
  have hdv_ne : dirDeriv4 S.ϑ x v ≠ 0 := by
    intro hdv0
    have horth : bilinForm4 (S.g x) (lorentzGrad4 S.g S.ϑ x) v = 0 := by
      rw [bilinForm4_lorentzGrad4_eq_dirDeriv4 (hg_lor x hx) v, hdv0]
    have hgrad_tl : quadForm4 (S.g x) (lorentzGrad4 S.g S.ϑ x) < 0 := by
      have h1 := bilinForm4_neg_lorentzGrad4_self (ϑ := S.ϑ) (hg_lor x hx)
      have h2 : quadForm4 (S.g x) (lorentzGrad4 S.g S.ϑ x) =
          bilinForm4 (S.g x) (-lorentzGrad4 S.g S.ϑ x) (-lorentzGrad4 S.g S.ϑ x) := by
        unfold quadForm4 bilinForm4
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        change S.g x μ ν * lorentzGrad4 S.g S.ϑ x μ * lorentzGrad4 S.g S.ϑ x ν =
          S.g x μ ν * -(lorentzGrad4 S.g S.ϑ x μ) * -(lorentzGrad4 S.g S.ϑ x ν)
        ring
      rw [h2, h1]
      exact S.ϑ_timelike_gradient x hx
    have hsp := spacelike_of_lorentzian_orth_timelike_ci (hg_lor x hx) hgrad_tl horth hv_ne
    linarith
  by_contra hnot_pos
  have hdv_neg : dirDeriv4 S.ϑ x v < 0 := lt_of_le_of_ne (le_of_not_gt hnot_pos) hdv_ne
  have hneg_caus : quadForm4 (S.g x) (-v) ≤ 0 := by
    unfold quadForm4 bilinForm4
    have heq : (∑ μ : Fin 4, ∑ ν : Fin 4, S.g x μ ν * (-v) μ * (-v) ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, S.g x μ ν * v μ * v ν := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      change S.g x μ ν * -(v μ) * -(v ν) = S.g x μ ν * v μ * v ν
      ring
    rw [heq]; exact hv_caus
  have hneg_dv : 0 < dirDeriv4 S.ϑ x (-v) := by
    have : dirDeriv4 S.ϑ x (-v) = -dirDeriv4 S.ϑ x v := by
      unfold dirDeriv4
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => by change (-v μ) * _ = -(v μ * _); ring
    rw [this]; linarith
  obtain ⟨hneg_fc, hneg_ne⟩ :=
    (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
      S.ϑ_timelike_gradient xU (-v)).mpr ⟨hneg_caus, hneg_dv⟩
  have hT₀_form_tl : G.form xU T₀ T₀ < 0 := by
    change matrixBilinCLM4 (S.g x) T₀ T₀ < 0
    rw [matrixBilinCLM4_apply]; exact hT₀_tl
  have hT₀_orient : G.form xU (T.field xU) T₀ < 0 := by
    change matrixBilinCLM4 (S.g x) (-lorentzGrad4 S.g S.ϑ x) T₀ < 0
    rw [matrixBilinCLM4_apply, bilinForm4_neg_left,
        bilinForm4_lorentzGrad4_eq_dirDeriv4 (hg_lor x hx) T₀]
    linarith
  have hpair_lt : G.form xU T₀ (-v) < 0 :=
    G.pair_neg_of_future (T.timelike xU) hT₀_form_tl hT₀_orient hneg_fc hneg_ne
  have hform_eq : G.form xU T₀ (-v) = -bilinForm4 (S.g x) T₀ v := by
    change matrixBilinCLM4 (S.g x) T₀ (-v) = -bilinForm4 (S.g x) T₀ v
    rw [matrixBilinCLM4_apply, bilinForm4_symm_of_isSymm (hg_lor x hx).isSymm,
        bilinForm4_neg_left, bilinForm4_symm_of_isSymm (hg_lor x hx).isSymm]
  rw [hform_eq] at hpair_lt
  linarith

/-- For every `R ≥ S.asympRadius` and every `q₀ ∈ S.Q`, `(0, q₀)` lies simultaneously to the
future and to the past inside `S.exteriorDomain` of points on `S.endMap4({t} × S²_R)`. -/
lemma exists_sphere_causal_flight {R : ℝ} (hR : S.asympRadius ≤ R)
    {q₀ : Vec3} (hq₀ : q₀ ∈ S.Q) :
    ∃ (y₁ y₂ : Vec3) (t₁ t₂ : ℝ),
      ‖y₁‖ = R ∧ ‖y₂‖ = R ∧
      CausalIn4 S.g S.ϑ S.exteriorDomain
        (S.endMap4 (spacetimePoint4 t₁ y₁)) (spacetimePoint4 0 q₀) ∧
      CausalIn4 S.g S.ϑ S.exteriorDomain
        (spacetimePoint4 0 q₀) (S.endMap4 (spacetimePoint4 t₂ y₂)) := by
  have hR_gt : S.R_end < R := lt_of_lt_of_le S.asympRadius_gt_R_end hR
  have hR_pos : 0 < R := lt_trans S.R_end_pos hR_gt
  have hp₀ : spacetimePoint4 0 q₀ ∈ S.exteriorDomain := by
    change spatialProj4 (spacetimePoint4 0 q₀) ∈ S.Q
    rwa [spatialProj4_spacetimePoint4_e4]
  obtain ⟨a, ha_im, b, hb_im, ha_p, hp_b⟩ := S.exterior_in_doc R hR_gt (spacetimePoint4 0 q₀) hp₀
  rcases ha_im with ⟨y_a, hy_a_R, hy_a_eq⟩
  rcases hb_im with ⟨y_b, hy_b_R, hy_b_eq⟩
  have hy_a_end : y_a ∈ exteriorBall3 S.R_end := lt_trans hR_gt hy_a_R
  have hy_b_end : y_b ∈ exteriorBall3 S.R_end := lt_trans hR_gt hy_b_R
  have ha_Qend : a ∈ stationaryCylinder4 S.Q_end := by
    change spatialProj4 a ∈ S.Q_end
    rw [← hy_a_eq]; exact S.Φ_end_maps hy_a_end
  have hb_Qend : b ∈ stationaryCylinder4 S.Q_end := by
    change spatialProj4 b ∈ S.Q_end
    rw [← hy_b_eq]; exact S.Φ_end_maps hy_b_end
  have hya_inv : S.Φ_end_inv (spatialProj4 a) = y_a := by
    rw [← hy_a_eq]; exact S.Φ_end_left_inv y_a hy_a_end
  have hyb_inv : S.Φ_end_inv (spatialProj4 b) = y_b := by
    rw [← hy_b_eq]; exact S.Φ_end_left_inv y_b hy_b_end
  let t_a : ℝ := a 0 - S.τ_end y_a
  let t_b : ℝ := b 0 - S.τ_end y_b
  have ha_repr : S.endMap4 (spacetimePoint4 t_a y_a) = a := by
    have : spacetimePoint4 t_a y_a = S.endMap4Inv a := by
      dsimp [t_a, endMap4Inv]; rw [hya_inv]
    rw [this]; exact S.endMap4_right_inv ha_Qend
  have hb_repr : S.endMap4 (spacetimePoint4 t_b y_b) = b := by
    have : spacetimePoint4 t_b y_b = S.endMap4Inv b := by
      dsimp [t_b, endMap4Inv]; rw [hyb_inv]
    rw [this]; exact S.endMap4_right_inv hb_Qend
  have hya_norm_pos : 0 < ‖y_a‖ := lt_trans hR_pos hy_a_R
  have hyb_norm_pos : 0 < ‖y_b‖ := lt_trans hR_pos hy_b_R
  let y₁ : Vec3 := (R / ‖y_a‖) • y_a
  let y₂ : Vec3 := (R / ‖y_b‖) • y_b
  have hy₁_norm : ‖y₁‖ = R := by
    dsimp [y₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hya_norm_pos),
        div_mul_cancel₀ R (ne_of_gt hya_norm_pos)]
  have hy₂_norm : ‖y₂‖ = R := by
    dsimp [y₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR_pos hyb_norm_pos),
        div_mul_cancel₀ R (ne_of_gt hyb_norm_pos)]
  let Δ_a : ℝ := ‖y_a‖ - R
  have hΔ_a_pos : 0 < Δ_a := sub_pos.mpr hy_a_R
  let t₁ : ℝ := t_a - 2 * Δ_a
  let z_in : ℝ → Vec4 := fun s =>
    spacetimePoint4 (t₁ + 2 * Δ_a * s) (((1 - s) * (R / ‖y_a‖) + s) • y_a)
  let c_in : ℝ → Vec4 := S.endMap4 ∘ z_in
  have hwave_cone : ∀ {z : Vec4} {v_z : Vec4} {Δ : ℝ},
      R ≤ ‖spatialProj4 z‖ → 0 < Δ →
      v_z 0 = 2 * Δ → ‖spatialProj4 v_z‖ = Δ →
      quadForm4 (S.g (S.endMap4 z)) (fderiv ℝ S.endMap4 z v_z) ≤ 0 ∧
      0 < dirDeriv4 S.ϑ (S.endMap4 z) (fderiv ℝ S.endMap4 z v_z) := by
    intro z v_z Δ hz_R hΔ_pos hv0 hv_sp
    have hz_half : R / 2 < ‖spatialProj4 z‖ := by linarith
    obtain ⟨hz_mem, hclose, _, _⟩ := S.g_end_far_bounds hR hz_half
    have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    have hd_end : DifferentiableAt ℝ S.endMap4 z :=
      ((S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).of_le
        (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hv_coord : ∀ i : Fin 3, |v_z i.succ| ≤ Δ := by
      intro i
      have hi : |spatialProj4 v_z i| ≤ ‖spatialProj4 v_z‖ :=
        vec3_abs_coord_le_norm (spatialProj4 v_z) i
      rw [hv_sp] at hi
      simpa [spatialProj4] using hi
    have hv_all : ∀ μ : Fin 4, |v_z μ| ≤ 2 * Δ := by
      intro μ
      cases μ using Fin.cases with
      | zero => rw [hv0, abs_of_pos (by positivity)]
      | succ i => exact (hv_coord i).trans (by linarith)
    have hv_sp_sq : ∑ i : Fin 3, (v_z i.succ) ^ 2 = Δ ^ 2 := by
      have h1 := vec3_sum_coord_sq (spatialProj4 v_z)
      rw [hv_sp] at h1
      simpa [spatialProj4] using h1
    have hη_quad : quadForm4 minkowskiMat4 v_z = -3 * Δ ^ 2 := by
      unfold quadForm4 bilinForm4
      simp only [minkowskiMat4, Matrix.diagonal_apply, Fin.sum_univ_four,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      have h3 : (v_z 1) ^ 2 + (v_z 2) ^ 2 + (v_z 3) ^ 2 = Δ ^ 2 := by
        simpa [Fin.sum_univ_three] using hv_sp_sq
      nlinarith [hv0, h3]
    have hquad_diff :
        |quadForm4 (S.g_end z) v_z - quadForm4 minkowskiMat4 v_z| ≤
          (16 / 2000 : ℝ) * (2 * Δ) ^ 2 := by
      unfold quadForm4 bilinForm4
      have hsub :
          (∑ μ : Fin 4, ∑ ν : Fin 4, S.g_end z μ ν * v_z μ * v_z ν) -
          (∑ μ : Fin 4, ∑ ν : Fin 4, minkowskiMat4 μ ν * v_z μ * v_z ν) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v_z μ * v_z ν := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hsub]
      calc |∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v_z μ * v_z ν|
          ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
              |(S.g_end z μ ν - minkowskiMat4 μ ν) * v_z μ * v_z ν| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, (1 / 2000 : ℝ) * (2 * Δ) * (2 * Δ) := by
            refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul
              (mul_le_mul (hclose μ ν) (hv_all μ) (abs_nonneg _) (by norm_num))
              (hv_all ν) (abs_nonneg _) (by positivity)
        _ = (16 / 2000 : ℝ) * (2 * Δ) ^ 2 := by simp; ring
    have hquad_neg : quadForm4 (S.g (S.endMap4 z)) (fderiv ℝ S.endMap4 z v_z) < 0 := by
      unfold quadForm4
      rw [← pullbackSym2_4_bilinForm4_eq hd_end]
      change quadForm4 (S.g_end z) v_z < 0
      have h1 := (abs_le.mp hquad_diff).2
      have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
      nlinarith
    have hT0_eq : fderiv ℝ S.endMap4 z (basisVec4 0) = basisVec4 0 := by
      have hlin : HasDerivAt (fun s : ℝ => stationaryFlow4 s z) (basisVec4 0) 0 := by
        refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
        simpa [stationaryFlow4] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 μ)).const_add (z μ)
      have hz0 : stationaryFlow4 0 z = z := by simp [stationaryFlow4]
      have hat : HasFDerivAt S.endMap4 (fderiv ℝ S.endMap4 z) (stationaryFlow4 0 z) := by
        rw [hz0]; exact hd_end.hasFDerivAt
      have hc1 := hat.comp_hasDerivAt 0 hlin
      have hfn : (S.endMap4 ∘ fun s : ℝ => stationaryFlow4 s z) =
          fun s : ℝ => stationaryFlow4 s (S.endMap4 z) := by
        funext s; exact S.endMap4_stationaryFlow s z
      rw [hfn] at hc1
      have hc2 : HasDerivAt (fun s : ℝ => stationaryFlow4 s (S.endMap4 z)) (basisVec4 0) 0 := by
        refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
        simpa [stationaryFlow4] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 μ)).const_add ((S.endMap4 z) μ)
      exact hc1.unique hc2
    have hT0_tl : quadForm4 (S.g (S.endMap4 z)) (basisVec4 0) < 0 := by
      unfold quadForm4
      rw [← hT0_eq, ← pullbackSym2_4_bilinForm4_eq hd_end]
      change bilinForm4 (S.g_end z) (basisVec4 0) (basisVec4 0) < 0
      have h00 : bilinForm4 (S.g_end z) (basisVec4 0) (basisVec4 0) = S.g_end z 0 0 := by
        unfold bilinForm4; simp [basisVec4_coord_ite]
      rw [h00]
      have hc00 := (abs_le.mp (hclose 0 0)).2
      have hη00 : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
      linarith
    have hpair_neg : bilinForm4 (S.g (S.endMap4 z)) (basisVec4 0) (fderiv ℝ S.endMap4 z v_z) < 0 := by
      conv_lhs => rw [← hT0_eq]
      rw [← pullbackSym2_4_bilinForm4_eq hd_end]
      change bilinForm4 (S.g_end z) (basisVec4 0) v_z < 0
      have hb0 : bilinForm4 (S.g_end z) (basisVec4 0) v_z =
          ∑ ν : Fin 4, S.g_end z 0 ν * v_z ν := by
        unfold bilinForm4; simp [basisVec4_coord_ite]
      rw [hb0]
      have hdiff0 :
          |(∑ ν : Fin 4, S.g_end z 0 ν * v_z ν) - (-2 * Δ)| ≤
            (4 / 2000 : ℝ) * (2 * Δ) := by
        have hη0 : ∑ ν : Fin 4, minkowskiMat4 0 ν * v_z ν = -2 * Δ := by
          simp [minkowskiMat4, Matrix.diagonal_apply, hv0]
        have hsub0 :
            (∑ ν : Fin 4, S.g_end z 0 ν * v_z ν) - (∑ ν : Fin 4, minkowskiMat4 0 ν * v_z ν) =
              ∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v_z ν := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ν _ => by ring
        rw [← hη0, hsub0]
        calc |∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v_z ν|
            ≤ ∑ ν : Fin 4, |(S.g_end z 0 ν - minkowskiMat4 0 ν) * v_z ν| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ν : Fin 4, (1 / 2000 : ℝ) * (2 * Δ) := by
              refine Finset.sum_le_sum fun ν _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hclose 0 ν) (hv_all ν) (abs_nonneg _) (by norm_num)
          _ = (4 / 2000 : ℝ) * (2 * Δ) := by simp; ring
      linarith [(abs_le.mp hdiff0).2]
    have hv_ne : fderiv ℝ S.endMap4 z v_z ≠ 0 := by
      intro h0; rw [h0] at hquad_neg
      unfold quadForm4 bilinForm4 at hquad_neg; simp at hquad_neg
    have hT0_fut : 0 < dirDeriv4 S.ϑ (S.endMap4 z) (basisVec4 0) := by
      have hr := S.ϑ_stationary_rate (S.endMap4 z) (S.endMap4_maps_exterior hz_mem)
      change dirDeriv4 S.ϑ (S.endMap4 z) (basisVec4 0) = 1 at hr
      linarith
    refine ⟨hquad_neg.le, ?_⟩
    exact S.dirDeriv4_temporal_pos_of_causal_pair_neg (S.endMap4_maps_exterior hz_mem)
      hT0_tl hT0_fut hquad_neg.le hv_ne hpair_neg
  have hz_in_R : ∀ s ∈ Icc (0 : ℝ) 1, R ≤ ‖spatialProj4 (z_in s)‖ := by
    intro s hs
    dsimp [z_in]
    rw [spatialProj4_spacetimePoint4_e4]
    have hcoeff_pos : 0 < (1 - s) * (R / ‖y_a‖) + s := by
      have h1 : 0 ≤ (1 - s) * (R / ‖y_a‖) :=
        mul_nonneg (sub_nonneg.mpr hs.2) (div_nonneg hR_pos.le hya_norm_pos.le)
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp; exact div_pos hR_pos hya_norm_pos
      · linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos]
    calc R = (1 - s) * R + s * R := by ring
      _ ≤ (1 - s) * R + s * ‖y_a‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hy_a_R.le hs.1)
      _ = ((1 - s) * (R / ‖y_a‖) + s) * ‖y_a‖ := by
          field_simp [ne_of_gt hya_norm_pos]
  have hz_in_sm : ContDiff ℝ (⊤ : ℕ∞) z_in := by
    have ht_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => t₁ + 2 * Δ_a * s) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hy_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ((1 - s) * (R / ‖y_a‖) + s) • y_a) :=
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add contDiff_id).smul contDiff_const
    exact contDiff_spacetimePoint4_e4.comp (ht_sm.prodMk hy_sm)
  have hc_in_piece : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_in := by
    have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    refine ⟨zero_lt_one, ?_, ?_, ?_⟩
    · intro s hs
      exact S.endMap4_maps_exterior (lt_of_lt_of_le hR_gt (hz_in_R s hs))
    · intro s hs
      have hz_mem : z_in s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) :=
        lt_of_lt_of_le hR_gt (hz_in_R s hs)
      exact (S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).comp s hz_in_sm.contDiffAt
    · intro s hs
      have hz_mem : z_in s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) :=
        lt_of_lt_of_le hR_gt (hz_in_R s hs)
      have hd_end : DifferentiableAt ℝ S.endMap4 (z_in s) :=
        ((S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).of_le
          (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      let v_in : Vec4 := spacetimePoint4 (2 * Δ_a) ((1 - R / ‖y_a‖) • y_a)
      have hz_hd : HasDerivAt z_in v_in s := by
        refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
        cases μ using Fin.cases with
        | zero =>
          change HasDerivAt (fun u : ℝ => t₁ + 2 * Δ_a * u) (2 * Δ_a) s
          simpa using ((hasDerivAt_id s).const_mul (2 * Δ_a)).const_add t₁
        | succ i =>
          change HasDerivAt (fun u : ℝ => ((1 - u) * (R / ‖y_a‖) + u) * y_a i)
            ((1 - R / ‖y_a‖) * y_a i) s
          have h1 : HasDerivAt (fun u : ℝ => ((1 - u) * (R / ‖y_a‖) + u) * y_a i)
              (((0 - 1) * (R / ‖y_a‖) + 1) * y_a i) s :=
            ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const
              (R / ‖y_a‖)).add (hasDerivAt_id s)).mul_const (y_a i)
          exact h1.congr_deriv (by ring)
      have hder_c : deriv c_in s = fderiv ℝ S.endMap4 (z_in s) v_in :=
        (hd_end.hasFDerivAt.comp_hasDerivAt s hz_hd).deriv
      rw [hder_c]
      have hv0 : v_in 0 = 2 * Δ_a := spacetimePoint4_zero_coord_e4 _ _
      have hv_sp : ‖spatialProj4 v_in‖ = Δ_a := by
        dsimp [v_in]
        rw [spatialProj4_spacetimePoint4_e4, norm_smul, Real.norm_eq_abs]
        have hpos_c : 0 < 1 - R / ‖y_a‖ := by
          rw [sub_pos, div_lt_one hya_norm_pos]; exact hy_a_R
        rw [abs_of_pos hpos_c]
        dsimp [Δ_a]
        field_simp [ne_of_gt hya_norm_pos]
      exact hwave_cone (hz_in_R s hs) hΔ_a_pos hv0 hv_sp
  have hc_in_0 : c_in 0 = S.endMap4 (spacetimePoint4 t₁ y₁) := by
    dsimp [c_in, z_in, y₁]; congr 2 <;> simp
  have hc_in_1 : c_in 1 = a := by
    have hz1 : z_in 1 = spacetimePoint4 t_a y_a := by
      dsimp [z_in, t₁]; congr 1; · ring
      · simp
    dsimp [c_in]; rw [hz1, ha_repr]
  let Δ_b : ℝ := ‖y_b‖ - R
  have hΔ_b_pos : 0 < Δ_b := sub_pos.mpr hy_b_R
  let t₂ : ℝ := t_b + 2 * Δ_b
  let z_out : ℝ → Vec4 := fun s =>
    spacetimePoint4 (t_b + 2 * Δ_b * s) (((1 - s) + s * (R / ‖y_b‖)) • y_b)
  let c_out : ℝ → Vec4 := S.endMap4 ∘ z_out
  have hz_out_R : ∀ s ∈ Icc (0 : ℝ) 1, R ≤ ‖spatialProj4 (z_out s)‖ := by
    intro s hs
    dsimp [z_out]
    rw [spatialProj4_spacetimePoint4_e4]
    have hcoeff_pos : 0 < (1 - s) + s * (R / ‖y_b‖) := by
      have h2 : 0 ≤ s * (R / ‖y_b‖) :=
        mul_nonneg hs.1 (div_nonneg hR_pos.le hyb_norm_pos.le)
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · simp; exact div_pos hR_pos hyb_norm_pos
      · linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos]
    calc R = (1 - s) * R + s * R := by ring
      _ ≤ (1 - s) * ‖y_b‖ + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left hy_b_R.le (sub_nonneg.mpr hs.2)) le_rfl
      _ = ((1 - s) + s * (R / ‖y_b‖)) * ‖y_b‖ := by
          field_simp [ne_of_gt hyb_norm_pos]
  have hz_out_sm : ContDiff ℝ (⊤ : ℕ∞) z_out := by
    have ht_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => t_b + 2 * Δ_b * s) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hy_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ((1 - s) + s * (R / ‖y_b‖)) • y_b) :=
      ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const)).smul contDiff_const
    exact contDiff_spacetimePoint4_e4.comp (ht_sm.prodMk hy_sm)
  have hc_out_piece : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_out := by
    have hU_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    refine ⟨zero_lt_one, ?_, ?_, ?_⟩
    · intro s hs
      exact S.endMap4_maps_exterior (lt_of_lt_of_le hR_gt (hz_out_R s hs))
    · intro s hs
      have hz_mem : z_out s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) :=
        lt_of_lt_of_le hR_gt (hz_out_R s hs)
      exact (S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).comp s hz_out_sm.contDiffAt
    · intro s hs
      have hz_mem : z_out s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) :=
        lt_of_lt_of_le hR_gt (hz_out_R s hs)
      have hd_end : DifferentiableAt ℝ S.endMap4 (z_out s) :=
        ((S.contDiffOn_endMap4.contDiffAt (hU_open.mem_nhds hz_mem)).of_le
          (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
      let v_out : Vec4 := spacetimePoint4 (2 * Δ_b) ((R / ‖y_b‖ - 1) • y_b)
      have hz_hd : HasDerivAt z_out v_out s := by
        refine vec4_hasDerivAt_iff_coords.mpr fun μ => ?_
        cases μ using Fin.cases with
        | zero =>
          change HasDerivAt (fun u : ℝ => t_b + 2 * Δ_b * u) (2 * Δ_b) s
          simpa using ((hasDerivAt_id s).const_mul (2 * Δ_b)).const_add t_b
        | succ i =>
          change HasDerivAt (fun u : ℝ => ((1 - u) + u * (R / ‖y_b‖)) * y_b i)
            ((R / ‖y_b‖ - 1) * y_b i) s
          have h1 : HasDerivAt (fun u : ℝ => ((1 - u) + u * (R / ‖y_b‖)) * y_b i)
              (((0 - 1) + 1 * (R / ‖y_b‖)) * y_b i) s :=
            (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
              ((hasDerivAt_id s).mul_const (R / ‖y_b‖))).mul_const (y_b i)
          exact h1.congr_deriv (by ring)
      have hder_c : deriv c_out s = fderiv ℝ S.endMap4 (z_out s) v_out :=
        (hd_end.hasFDerivAt.comp_hasDerivAt s hz_hd).deriv
      rw [hder_c]
      have hv0 : v_out 0 = 2 * Δ_b := spacetimePoint4_zero_coord_e4 _ _
      have hv_sp : ‖spatialProj4 v_out‖ = Δ_b := by
        dsimp [v_out]
        rw [spatialProj4_spacetimePoint4_e4, norm_smul, Real.norm_eq_abs]
        have hneg_c : R / ‖y_b‖ - 1 < 0 := by
          rw [sub_neg, div_lt_one hyb_norm_pos]; exact hy_b_R
        rw [abs_of_neg hneg_c]
        dsimp [Δ_b]
        field_simp [ne_of_gt hyb_norm_pos]; ring
      exact hwave_cone (hz_out_R s hs) hΔ_b_pos hv0 hv_sp
  have hc_out_0 : c_out 0 = b := by
    have hz0 : z_out 0 = spacetimePoint4 t_b y_b := by
      dsimp [z_out]; congr 1 <;> simp
    dsimp [c_out]; rw [hz0, hb_repr]
  have hc_out_1 : c_out 1 = S.endMap4 (spacetimePoint4 t₂ y₂) := by
    dsimp [c_out, z_out, t₂, y₂]; congr 2; · ring
    · simp
  have h1_mem : S.endMap4 (spacetimePoint4 t₁ y₁) ∈ S.exteriorDomain := by
    rw [← hc_in_0]; exact hc_in_piece.2.1 ⟨le_rfl, zero_le_one⟩
  have h2_mem : S.endMap4 (spacetimePoint4 t₂ y₂) ∈ S.exteriorDomain := by
    rw [← hc_out_1]; exact hc_out_piece.2.1 ⟨zero_le_one, le_rfl⟩
  refine ⟨y₁, y₂, t₁, t₂, hy₁_norm, hy₂_norm, ?_, ?_⟩
  · exact ⟨h1_mem, hp₀,
      Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨0, 1, c_in, hc_in_piece, hc_in_0, hc_in_1⟩)
        ha_p.2.2⟩
  · exact ⟨hp₀, h2_mem,
      Relation.ReflTransGen.trans hp_b.2.2
        (Relation.ReflTransGen.single ⟨0, 1, c_out, hc_out_piece, hc_out_0, hc_out_1⟩)⟩

/-- **Stationary Killing Energy Conservation (`killing_energy_const_along_geodesic`)**:
along any smooth affine geodesic `γ` in `S.exteriorDomain`, the stationary Killing energy
`bilinForm4 (S.g (γ s)) (deriv γ s) (basisVec4 0)` has zero derivative everywhere. -/
lemma hasDerivAt_killing_energy_zero_along_geodesic
    {γ : ℝ → Vec4} {s₀ : ℝ}
    (hγ_sm : ContDiffAt ℝ (⊤ : ℕ∞) γ s₀)
    (hγ_mem : γ s₀ ∈ S.exteriorDomain)
    (hgeod : covAccelVec4 S.g (γ s₀) (deriv γ s₀) (deriv (deriv γ) s₀) = 0) :
    HasDerivAt (fun s => bilinForm4 (S.g (γ s)) (deriv γ s) (basisVec4 0)) 0 s₀ := by
  have hx_amb : γ s₀ ∈ S.exteriorDomain := hγ_mem
  have hlor := S.vacuum.lorentzian (γ s₀) hx_amb
  let v := deriv γ s₀
  let a := deriv (deriv γ) s₀
  have hγ_d1 : HasDerivAt γ v s₀ :=
    ((hγ_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hγ_d2 : HasDerivAt (deriv γ) a s₀ := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (fderiv ℝ γ u) (1 : ℝ)) s₀ :=
      (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp s₀
        (hγ_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have heq : deriv γ = fun u => (fderiv ℝ γ u) (1 : ℝ) := funext fun _ => rfl
    change HasDerivAt (deriv γ) (deriv (deriv γ) s₀) s₀
    rw [heq]
    exact ((hfd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  unfold bilinForm4
  have hterm : ∀ ν τ : Fin 4,
      HasDerivAt (fun s => S.g (γ s) ν τ * deriv γ s ν * (basisVec4 0 : Vec4) τ)
        ((∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
          (basisVec4 0 : Vec4) τ +
          S.g (γ s₀) ν τ * a ν * (basisVec4 0 : Vec4) τ) s₀ := by
    intro ν τ
    have hg_d : DifferentiableAt ℝ (fun z => S.g z ν τ) (γ s₀) :=
      (((S.vacuum.smooth ν τ).contDiffAt
        (S.isOpen_exteriorDomain.mem_nhds hx_amb)).of_le
        (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
    have hg_s : HasDerivAt (fun s => S.g (γ s) ν τ)
        (∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) s₀ := by
      have h1 := hg_d.hasFDerivAt.comp_hasDerivAt s₀ hγ_d1
      rwa [fderiv_apply_eq_sum_pderiv4_qh hg_d v] at h1
    have hv_s : HasDerivAt (fun s => deriv γ s ν) (a ν) s₀ :=
      (vec4_hasDerivAt_iff_coords.mp hγ_d2) ν
    exact ((hg_s.mul hv_s).mul_const ((basisVec4 0 : Vec4) τ)).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun s => ∑ ν : Fin 4, ∑ τ : Fin 4, S.g (γ s) ν τ * deriv γ s ν * (basisVec4 0 : Vec4) τ)
      (∑ ν : Fin 4, ∑ τ : Fin 4,
        ((∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
          (basisVec4 0 : Vec4) τ +
          S.g (γ s₀) ν τ * a ν * (basisVec4 0 : Vec4) τ)) s₀ := by
    have hfn : (fun s => ∑ ν : Fin 4, ∑ τ : Fin 4,
        S.g (γ s) ν τ * deriv γ s ν * (basisVec4 0 : Vec4) τ) =
        ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
          ∑ τ ∈ (Finset.univ : Finset (Fin 4)),
            fun s => S.g (γ s) ν τ * deriv γ s ν * (basisVec4 0 : Vec4) τ := by
      funext s; simp only [Finset.sum_apply]
    rw [hfn]
    exact HasDerivAt.sum fun ν _ => HasDerivAt.sum fun τ _ => hterm ν τ
  refine hsum.congr_deriv ?_
  have hcov := bilinForm4_covAccelVec4_eq hlor.isSymm (ne_of_lt hlor.det_neg) v a (basisVec4 0)
  change bilinForm4 (S.g (γ s₀)) (covAccelVec4 S.g (γ s₀) v a) (basisVec4 0) = _ at hcov
  rw [hgeod] at hcov
  have hlhs0 : bilinForm4 (S.g (γ s₀)) 0 (basisVec4 0) = 0 := by
    unfold bilinForm4; simp
  rw [hlhs0] at hcov
  have hzero_term :
      (∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
        pderiv4 τ (fun z => S.g z α ν) (γ s₀) * v α * v ν * (basisVec4 0 : Vec4) τ) = 0 := by
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun ν _ =>
      Finset.sum_eq_zero fun τ _ => ?_
    cases τ using Fin.cases with
    | zero =>
      rw [S.pderiv4_zero_metric hx_amb α ν]; ring
    | succ i =>
      have : (basisVec4 0 : Vec4) i.succ = 0 := by rw [basisVec4_coord_ite]; simp
      rw [this]; ring
  rw [hzero_term, mul_zero, sub_zero] at hcov
  have hrew :
      (∑ ν : Fin 4, ∑ τ : Fin 4,
        ((∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
          (basisVec4 0 : Vec4) τ +
          S.g (γ s₀) ν τ * a ν * (basisVec4 0 : Vec4) τ)) =
      bilinForm4 (S.g (γ s₀)) a (basisVec4 0) +
        ∑ α : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4,
          pderiv4 α (fun z => S.g z ν τ) (γ s₀) * v α * v ν * (basisVec4 0 : Vec4) τ := by
    have h1 :
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          ((∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
            (basisVec4 0 : Vec4) τ +
            S.g (γ s₀) ν τ * a ν * (basisVec4 0 : Vec4) τ)) =
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          (∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
            (basisVec4 0 : Vec4) τ) +
        bilinForm4 (S.g (γ s₀)) a (basisVec4 0) := by
      unfold bilinForm4
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_add_distrib
    rw [h1, add_comm]
    congr 1
    calc (∑ ν : Fin 4, ∑ τ : Fin 4,
            (∑ α : Fin 4, v α * pderiv4 α (fun z => S.g z ν τ) (γ s₀)) * v ν *
              (basisVec4 0 : Vec4) τ)
        = ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ α : Fin 4,
            pderiv4 α (fun z => S.g z ν τ) (γ s₀) * v α * v ν * (basisVec4 0 : Vec4) τ := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ ν : Fin 4, ∑ α : Fin 4, ∑ τ : Fin 4,
            pderiv4 α (fun z => S.g z ν τ) (γ s₀) * v α * v ν * (basisVec4 0 : Vec4) τ := by
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hrew]
  exact hcov.symm

/-- Far-zone null velocity and stationary Killing-energy bounds on `{z | R / 2 < ‖spatialProj4 z‖}`:
any null vector `v` of `S.g_end z` with `0 < v 0` satisfies `(98 / 100) (v 0)² ≤ ‖spatialProj4 v‖² ≤
(102 / 100) (v 0)²`, `|v μ| ≤ (11 / 10) (v 0)`, and `(98 / 100) (v 0) ≤ -g_end(e₀, v) ≤
(102 / 100) (v 0)`. -/
lemma g_end_null_vel_and_energy_bounds {R : ℝ} (hR : S.asympRadius ≤ R) {z : Vec4}
    (hz : R / 2 < ‖spatialProj4 z‖) {v : Vec4}
    (hv0 : 0 < v 0) (hnull : quadForm4 (S.g_end z) v = 0) :
    (98 / 100 : ℝ) * (v 0) ^ 2 ≤ ‖spatialProj4 v‖ ^ 2 ∧
    ‖spatialProj4 v‖ ^ 2 ≤ (102 / 100 : ℝ) * (v 0) ^ 2 ∧
    (∀ μ : Fin 4, |v μ| ≤ (11 / 10 : ℝ) * v 0) ∧
    (98 / 100 : ℝ) * v 0 ≤ -bilinForm4 (S.g_end z) (basisVec4 0) v ∧
    -bilinForm4 (S.g_end z) (basisVec4 0) v ≤ (102 / 100 : ℝ) * v 0 := by
  obtain ⟨_, hclose, _, _⟩ := S.g_end_far_bounds hR hz
  let u : Vec3 := spatialProj4 v
  have hu_sq : ∑ i : Fin 3, (v i.succ) ^ 2 = ‖u‖ ^ 2 := by
    have h1 := vec3_sum_coord_sq u
    simpa [u, spatialProj4] using h1
  have hv_abs_le : ∀ i : Fin 3, |v i.succ| ≤ ‖u‖ := fun i => by
    simpa [u, spatialProj4] using vec3_abs_coord_le_norm u i
  have hsum_v : ∑ μ : Fin 4, |v μ| ≤ v 0 + 3 * ‖u‖ := by
    rw [Fin.sum_univ_four, abs_of_pos hv0]
    have h1 : |v 1| ≤ ‖u‖ := hv_abs_le 0
    have h2 : |v 2| ≤ ‖u‖ := hv_abs_le 1
    have h3 : |v 3| ≤ ‖u‖ := hv_abs_le 2
    linarith
  have hη_quad : quadForm4 minkowskiMat4 v = -(v 0) ^ 2 + ‖u‖ ^ 2 := by
    unfold quadForm4 bilinForm4
    simp only [minkowskiMat4, Matrix.diagonal_apply, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have h3 : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 = ‖u‖ ^ 2 := by
      simpa [Fin.sum_univ_three] using hu_sq
    linarith
  have hquad_err :
      |-(v 0) ^ 2 + ‖u‖ ^ 2| ≤ (1 / 2000 : ℝ) * (v 0 + 3 * ‖u‖) ^ 2 := by
    have hdiff : -(v 0) ^ 2 + ‖u‖ ^ 2 =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v μ * v ν) := by
      have h1 : quadForm4 (S.g_end z) v - quadForm4 minkowskiMat4 v =
          ∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v μ * v ν := by
        unfold quadForm4 bilinForm4
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hnull, hη_quad] at h1
      linarith
    rw [hdiff, abs_neg]
    calc |∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z μ ν - minkowskiMat4 μ ν) * v μ * v ν|
        ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |(S.g_end z μ ν - minkowskiMat4 μ ν) * v μ * v ν| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, (1 / 2000 : ℝ) * |v μ| * |v ν| := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hclose μ ν) le_rfl (abs_nonneg _) (by norm_num))
            le_rfl (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = (1 / 2000 : ℝ) * (∑ μ : Fin 4, |v μ|) ^ 2 := by
          simp only [Fin.sum_univ_four]; ring
      _ ≤ (1 / 2000 : ℝ) * (v 0 + 3 * ‖u‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact sq_le_sq' (by linarith [Finset.sum_nonneg (fun μ (_ : μ ∈ Finset.univ) => abs_nonneg (v μ)), norm_nonneg u]) hsum_v
  have hsq_young : (v 0 + 3 * ‖u‖) ^ 2 ≤ 2 * (v 0) ^ 2 + 18 * ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (v 0 - 3 * ‖u‖)]
  have herr2 : |-(v 0) ^ 2 + ‖u‖ ^ 2| ≤ (1 / 2000 : ℝ) * (2 * (v 0) ^ 2 + 18 * ‖u‖ ^ 2) :=
    hquad_err.trans (mul_le_mul_of_nonneg_left hsq_young (by norm_num))
  have hlo : (98 / 100 : ℝ) * (v 0) ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 := (abs_le.mp herr2).1
    have h2 := sq_nonneg (v 0)
    linarith
  have hhi : ‖u‖ ^ 2 ≤ (102 / 100 : ℝ) * (v 0) ^ 2 := by
    have h1 := (abs_le.mp herr2).2
    have h2 := sq_nonneg (v 0)
    linarith
  have hu_le_11 : ‖u‖ ≤ (11 / 10 : ℝ) * v 0 := by
    have h1 : ‖u‖ ^ 2 ≤ ((11 / 10 : ℝ) * v 0) ^ 2 := by
      calc ‖u‖ ^ 2 ≤ (102 / 100 : ℝ) * (v 0) ^ 2 := hhi
        _ ≤ (121 / 100 : ℝ) * (v 0) ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = ((11 / 10 : ℝ) * v 0) ^ 2 := by ring
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (by positivity)] at hrt
  have hv_coord_bd : ∀ μ : Fin 4, |v μ| ≤ (11 / 10 : ℝ) * v 0 := by
    intro μ
    cases μ using Fin.cases with
    | zero => rw [abs_of_pos hv0]; linarith
    | succ i => exact (hv_abs_le i).trans hu_le_11
  have hen_diff :
      |(-bilinForm4 (S.g_end z) (basisVec4 0) v) - v 0| ≤ (1 / 100 : ℝ) * v 0 := by
    have hb0 : bilinForm4 (S.g_end z) (basisVec4 0) v = ∑ ν : Fin 4, S.g_end z 0 ν * v ν := by
      unfold bilinForm4; simp [basisVec4_coord_ite]
    have hη0 : -∑ ν : Fin 4, minkowskiMat4 0 ν * v ν = v 0 := by
      simp [minkowskiMat4, Matrix.diagonal_apply]
    have hsub : (-∑ ν : Fin 4, S.g_end z 0 ν * v ν) - (-∑ ν : Fin 4, minkowskiMat4 0 ν * v ν) =
        -∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v ν := by
      have h1 : (∑ ν : Fin 4, S.g_end z 0 ν * v ν) - (∑ ν : Fin 4, minkowskiMat4 0 ν * v ν) =
          ∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v ν := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      linarith
    rw [hb0, ← hη0, hsub, hη0, abs_neg]
    calc |∑ ν : Fin 4, (S.g_end z 0 ν - minkowskiMat4 0 ν) * v ν|
        ≤ ∑ ν : Fin 4, |(S.g_end z 0 ν - minkowskiMat4 0 ν) * v ν| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ν : Fin 4, (1 / 2000 : ℝ) * ((11 / 10 : ℝ) * v 0) := by
          refine Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hclose 0 ν) (hv_coord_bd ν) (abs_nonneg _) (by norm_num)
      _ = (22 / 10000 : ℝ) * v 0 := by simp; ring
      _ ≤ (1 / 100 : ℝ) * v 0 := mul_le_mul_of_nonneg_right (by norm_num) hv0.le
  exact ⟨hlo, hhi, hv_coord_bd,
    by linarith [(abs_le.mp hen_diff).1],
    by linarith [(abs_le.mp hen_diff).2]⟩

/-- Pointwise radial magnitude for a `g_end`-null vector `v` orthogonal to `{t₀} × S²_R`:
`|⟪y₀, spatialProj4 v⟫ / R| ≥ (95 / 100) * v 0`. -/
lemma g_end_null_orth_sphere_radial_abs {R : ℝ} (hR : S.asympRadius ≤ R)
    {t₀ : ℝ} {y₀ : Vec3} (hy₀ : ‖y₀‖ = R)
    {v : Vec4} (hv0 : 0 < v 0) (hnull : quadForm4 (S.g_end (spacetimePoint4 t₀ y₀)) v = 0)
    (horth : ∀ w : Vec3, @inner ℝ Vec3 _ y₀ w = 0 →
      bilinForm4 (S.g_end (spacetimePoint4 t₀ y₀)) v (spacetimePoint4 0 w) = 0) :
    (95 / 100 : ℝ) * v 0 ≤ |@inner ℝ Vec3 _ y₀ (spatialProj4 v) / R| := by
  let z₀ := spacetimePoint4 t₀ y₀
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hz₀_half : R / 2 < ‖spatialProj4 z₀‖ := by
    dsimp [z₀]; rw [spatialProj4_spacetimePoint4_e4, hy₀]; linarith
  obtain ⟨_, hclose, _, _⟩ := S.g_end_far_bounds hR hz₀_half
  obtain ⟨hlo, _, hv_bd, _, _⟩ := S.g_end_null_vel_and_energy_bounds hR hz₀_half hv0 hnull
  let u : Vec3 := spatialProj4 v
  let c_rad : ℝ := @inner ℝ Vec3 _ y₀ u / R ^ 2
  let u_tan : Vec3 := u - c_rad • y₀
  have hy₀_inner : @inner ℝ Vec3 _ y₀ y₀ = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hy₀]
  have hutan_orth : @inner ℝ Vec3 _ y₀ u_tan = 0 := by
    dsimp [u_tan, c_rad]
    rw [inner_sub_right, real_inner_smul_right, hy₀_inner]
    field_simp [ne_of_gt hR_pos]; ring
  have hpyth : ‖u‖ ^ 2 = (@inner ℝ Vec3 _ y₀ u / R) ^ 2 + ‖u_tan‖ ^ 2 := by
    have hu_eq : u = u_tan + c_rad • y₀ := by dsimp [u_tan]; abel
    conv_lhs => rw [hu_eq]
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm y₀ u_tan, hutan_orth,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hy₀]
    have hsq : (|c_rad| * R) ^ 2 = (@inner ℝ Vec3 _ y₀ u / R) ^ 2 := by
      rw [mul_pow, sq_abs]
      dsimp [c_rad]
      field_simp [ne_of_gt hR_pos]
    linarith
  -- Bound `‖u_tan‖ ≤ (1 / 100) * v 0` from `bilinForm4 (g_end z₀) v (0, u_tan) = 0`
  let w₄ : Vec4 := spacetimePoint4 0 u_tan
  have hw₄_bd : ∀ ν : Fin 4, |w₄ ν| ≤ ‖u_tan‖ := by
    intro ν
    cases ν using Fin.cases with
    | zero =>
      change |(0 : ℝ)| ≤ ‖u_tan‖
      rw [abs_zero]; exact norm_nonneg _
    | succ i =>
      change |u_tan i| ≤ ‖u_tan‖
      exact vec3_abs_coord_le_norm u_tan i
  have hη_vw : bilinForm4 minkowskiMat4 v w₄ = ‖u_tan‖ ^ 2 := by
    have hdot : @inner ℝ Vec3 _ u u_tan = ‖u_tan‖ ^ 2 := by
      have hu_eq : u = u_tan + c_rad • y₀ := by dsimp [u_tan]; abel
      conv_lhs => rw [hu_eq]
      rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, hutan_orth,
          mul_zero, add_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hdot
    unfold bilinForm4
    simp only [minkowskiMat4, Matrix.diagonal_apply, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte]
    have hw0 : w₄ 0 = 0 := rfl
    have hw1 : w₄ 1 = u_tan 0 := rfl
    have hw2 : w₄ 2 = u_tan 1 := rfl
    have hw3 : w₄ 3 = u_tan 2 := rfl
    have hv1 : v 1 = u 0 := rfl
    have hv2 : v 2 = u 1 := rfl
    have hv3 : v 3 = u 2 := rfl
    rw [hw0, hw1, hw2, hw3, hv1, hv2, hv3]
    simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hdot
  have horth_w := horth u_tan hutan_orth
  have hutan_sq_bd : ‖u_tan‖ ^ 2 ≤ (1 / 100 : ℝ) * v 0 * ‖u_tan‖ := by
    have hdiff : ‖u_tan‖ ^ 2 =
        -∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z₀ μ ν - minkowskiMat4 μ ν) * v μ * w₄ ν := by
      have h1 : bilinForm4 (S.g_end z₀) v w₄ - bilinForm4 minkowskiMat4 v w₄ =
          ∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z₀ μ ν - minkowskiMat4 μ ν) * v μ * w₄ ν := by
        unfold bilinForm4
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [horth_w, hη_vw] at h1
      linarith
    calc ‖u_tan‖ ^ 2 ≤ |‖u_tan‖ ^ 2| := le_abs_self _
      _ = |∑ μ : Fin 4, ∑ ν : Fin 4, (S.g_end z₀ μ ν - minkowskiMat4 μ ν) * v μ * w₄ ν| := by
          rw [hdiff, abs_neg]
      _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |(S.g_end z₀ μ ν - minkowskiMat4 μ ν) * v μ * w₄ ν| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4,
            (1 / 2000 : ℝ) * ((11 / 10 : ℝ) * v 0) * ‖u_tan‖ := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hclose μ ν) (hv_bd μ) (abs_nonneg _) (by norm_num))
            (hw₄_bd ν) (abs_nonneg _) (by positivity)
      _ = (88 / 10000 : ℝ) * v 0 * ‖u_tan‖ := by simp; ring
      _ ≤ (1 / 100 : ℝ) * v 0 * ‖u_tan‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) hv0.le) (norm_nonneg _)
  have hutan_le : ‖u_tan‖ ≤ (1 / 100 : ℝ) * v 0 := by
    by_cases h0 : ‖u_tan‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖u_tan‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hutan_sq_le : ‖u_tan‖ ^ 2 ≤ (1 / 10000 : ℝ) * (v 0) ^ 2 := by
    calc ‖u_tan‖ ^ 2 ≤ ((1 / 100 : ℝ) * v 0) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg u_tan]) hutan_le
      _ = (1 / 10000 : ℝ) * (v 0) ^ 2 := by ring
  have hrad_sq : ((95 / 100 : ℝ) * v 0) ^ 2 ≤ (@inner ℝ Vec3 _ y₀ u / R) ^ 2 := by
    nlinarith [hlo, hpyth, hutan_sq_le]
  have hrt := Real.sqrt_le_sqrt hrad_sq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs] at hrt

/-- **Strict Radial Convexity Along Far-Zone Null Geodesics (`g_end_null_geod_normSq_convex`)**:
along any smooth curve `z : ℝ → Vec4` at `s` with `3 * R / 4 ≤ ‖spatialProj4 (z s)‖`
(`R ≥ S.asympRadius`), `0 < deriv z s 0`, `quadForm4 (S.g_end (z s)) (deriv z s) = 0`, and
`covAccelVec4 S.g_end (z s) (deriv z s) (deriv (deriv z) s) = 0`, the squared Euclidean spatial
radius `f_r(u) = ‖spatialProj4 (z u)‖²` satisfies `f_r'(s) = 2 ⟪y(s), y'(s)⟫` and `0 < f_r''(s)`. -/
lemma g_end_null_geod_normSq_convex {R : ℝ} (hR : S.asympRadius ≤ R)
    {z : ℝ → Vec4} {s : ℝ} (hz_sm : ContDiffAt ℝ (⊤ : ℕ∞) z s)
    (hz_rad : 3 * R / 4 ≤ ‖spatialProj4 (z s)‖)
    (hv0 : 0 < deriv z s 0)
    (hnull : quadForm4 (S.g_end (z s)) (deriv z s) = 0)
    (hgeod : covAccelVec4 S.g_end (z s) (deriv z s) (deriv (deriv z) s) = 0) :
    HasDerivAt (fun u => ‖spatialProj4 (z u)‖ ^ 2)
      (2 * @inner ℝ Vec3 _ (spatialProj4 (z s)) (spatialProj4 (deriv z s))) s ∧
    0 < deriv (deriv (fun u => ‖spatialProj4 (z u)‖ ^ 2)) s := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hz_half : R / 2 < ‖spatialProj4 (z s)‖ := by linarith
  let r : ℝ := ‖spatialProj4 (z s)‖
  have hr_pos : 0 < r := lt_trans (half_pos hR_pos) hz_half
  have hR_caf : 4000 * (S.C_af + 1) ≤ R := (le_max_right _ _).trans hR
  have hr_ge_3000 : 3000 * S.C_af ≤ r := by
    have : 3 * R / 4 ≤ r := hz_rad
    linarith [S.C_af_pos]
  obtain ⟨_, _, _, hchr⟩ := S.g_end_far_bounds hR hz_half
  obtain ⟨hlo, _, hv_bd, _, _⟩ := S.g_end_null_vel_and_energy_bounds hR hz_half hv0 hnull
  have hfn_eq : (fun u => ‖spatialProj4 (z u)‖ ^ 2) =
      fun u => ∑ i : Fin 3, (z u i.succ) ^ 2 := by
    funext u
    have h1 := (vec3_sum_coord_sq (spatialProj4 (z u))).symm
    simpa [spatialProj4] using h1
  -- Differentiate `∑ i, (z u i.succ)^2` twice on a neighborhood of `s`
  have hev_sm : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ z u := by
    filter_upwards [(hz_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).eventually (by simp)] with u hu
    exact hu.differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hd1_at : ∀ u, DifferentiableAt ℝ z u →
      HasDerivAt (fun w => ∑ i : Fin 3, (z w i.succ) ^ 2)
        (2 * ∑ i : Fin 3, z u i.succ * deriv z u i.succ) u := by
    intro u hzu
    have hzd : HasDerivAt z (deriv z u) u := hzu.hasDerivAt
    have hsum : HasDerivAt (fun w => ∑ i : Fin 3, (z w i.succ) ^ 2)
        (∑ i : Fin 3, 2 * z u i.succ * deriv z u i.succ) u := by
      have hfn : (fun w => ∑ i : Fin 3, (z w i.succ) ^ 2) =
          ∑ i ∈ (Finset.univ : Finset (Fin 3)), fun w => (z w i.succ) ^ 2 := by
        funext w; simp only [Finset.sum_apply]
      rw [hfn]
      refine HasDerivAt.sum fun i _ => ?_
      have hi : HasDerivAt (fun w => z w i.succ) (deriv z u i.succ) u :=
        (vec4_hasDerivAt_iff_coords.mp hzd) i.succ
      have hsq_fn : (fun w => (z w i.succ) ^ 2) = fun w => z w i.succ * z w i.succ := by
        funext w; ring
      rw [hsq_fn]
      exact (hi.mul hi).congr_deriv (by ring)
    refine hsum.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hinner_eq : 2 * @inner ℝ Vec3 _ (spatialProj4 (z s)) (spatialProj4 (deriv z s)) =
      2 * ∑ i : Fin 3, z s i.succ * deriv z s i.succ := by
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, spatialProj4, Fin.sum_univ_three, mul_comm]
  have hfirst : HasDerivAt (fun u => ‖spatialProj4 (z u)‖ ^ 2)
      (2 * @inner ℝ Vec3 _ (spatialProj4 (z s)) (spatialProj4 (deriv z s))) s := by
    rw [hfn_eq, hinner_eq]
    exact hd1_at s (((hz_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)))
  -- Second derivative at `s`
  have hzd1 : HasDerivAt z (deriv z s) s :=
    ((hz_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hzd2 : HasDerivAt (deriv z) (deriv (deriv z) s) s := by
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (fderiv ℝ z u) (1 : ℝ)) s :=
      (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp s
        (hz_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have heq : deriv z = fun u => (fderiv ℝ z u) (1 : ℝ) := funext fun _ => rfl
    change HasDerivAt (deriv z) (deriv (deriv z) s) s
    rw [heq]
    exact ((hfd.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hd2_raw : HasDerivAt (fun u => 2 * ∑ i : Fin 3, z u i.succ * deriv z u i.succ)
      (2 * ∑ i : Fin 3, ((deriv z s i.succ) ^ 2 + z s i.succ * deriv (deriv z) s i.succ)) s := by
    have hsum : HasDerivAt (fun u => ∑ i : Fin 3, z u i.succ * deriv z u i.succ)
        (∑ i : Fin 3, (deriv z s i.succ * deriv z s i.succ +
          z s i.succ * deriv (deriv z) s i.succ)) s := by
      have hfn : (fun u => ∑ i : Fin 3, z u i.succ * deriv z u i.succ) =
          ∑ i ∈ (Finset.univ : Finset (Fin 3)), fun u => z u i.succ * deriv z u i.succ := by
        funext u; simp only [Finset.sum_apply]
      rw [hfn]
      refine HasDerivAt.sum fun i _ => ?_
      exact ((vec4_hasDerivAt_iff_coords.mp hzd1 i.succ).mul
        (vec4_hasDerivAt_iff_coords.mp hzd2 i.succ))
    refine (hsum.const_mul 2).congr_deriv ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hev_d1 : deriv (fun u => ‖spatialProj4 (z u)‖ ^ 2) =ᶠ[𝓝 s]
      fun u => 2 * ∑ i : Fin 3, z u i.succ * deriv z u i.succ := by
    filter_upwards [hev_sm] with u hzu
    rw [hfn_eq]
    exact (hd1_at u hzu).deriv
  have hd2_eq : deriv (deriv (fun u => ‖spatialProj4 (z u)‖ ^ 2)) s =
      2 * ∑ i : Fin 3, ((deriv z s i.succ) ^ 2 + z s i.succ * deriv (deriv z) s i.succ) :=
    (hd2_raw.congr_of_eventuallyEq hev_d1).deriv
  -- Bound `|deriv (deriv z) s i.succ|` using `hgeod` and `hchr`
  have haccel_bd : ∀ i : Fin 3,
      |deriv (deriv z) s i.succ| ≤ (240 * S.C_af / r ^ 2) * (deriv z s 0) ^ 2 := by
    intro i
    have h0 := congr_arg (fun w : Vec4 => w i.succ) hgeod
    change deriv (deriv z) s i.succ +
      ∑ α : Fin 4, ∑ ν : Fin 4,
        christoffel4 S.g_end (z s) i.succ α ν * deriv z s α * deriv z s ν = 0 at h0
    have heq_neg : deriv (deriv z) s i.succ =
        -∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g_end (z s) i.succ α ν * deriv z s α * deriv z s ν := by linarith
    rw [heq_neg, abs_neg]
    calc |∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g_end (z s) i.succ α ν * deriv z s α * deriv z s ν|
        ≤ ∑ α : Fin 4, ∑ ν : Fin 4,
            |christoffel4 S.g_end (z s) i.succ α ν * deriv z s α * deriv z s ν| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _α : Fin 4, ∑ _ν : Fin 4,
            (12 * S.C_af / r ^ 2) * ((11 / 10 : ℝ) * deriv z s 0) *
              ((11 / 10 : ℝ) * deriv z s 0) := by
          refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hchr i.succ α ν) (hv_bd α) (abs_nonneg _)
              (div_nonneg (by linarith [S.C_af_pos]) (sq_nonneg r)))
            (hv_bd ν) (abs_nonneg _)
            (mul_nonneg (div_nonneg (by linarith [S.C_af_pos]) (sq_nonneg r))
              (by linarith))
      _ = (5808 / 25 : ℝ) * (S.C_af / r ^ 2) * (deriv z s 0) ^ 2 := by simp; ring
      _ ≤ (240 * S.C_af / r ^ 2) * (deriv z s 0) ^ 2 := by
          have h1 : (5808 / 25 : ℝ) ≤ 240 := by norm_num
          have h2 : 0 ≤ (S.C_af / r ^ 2) * (deriv z s 0) ^ 2 :=
            mul_nonneg (div_nonneg S.C_af_pos.le (sq_nonneg r)) (sq_nonneg _)
          calc (5808 / 25 : ℝ) * (S.C_af / r ^ 2) * (deriv z s 0) ^ 2
              = (5808 / 25 : ℝ) * ((S.C_af / r ^ 2) * (deriv z s 0) ^ 2) := by ring
            _ ≤ 240 * ((S.C_af / r ^ 2) * (deriv z s 0) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ = (240 * S.C_af / r ^ 2) * (deriv z s 0) ^ 2 := by ring
  have hdot_accel_bd :
      |∑ i : Fin 3, z s i.succ * deriv (deriv z) s i.succ| ≤
        (3 / 10 : ℝ) * (deriv z s 0) ^ 2 := by
    calc |∑ i : Fin 3, z s i.succ * deriv (deriv z) s i.succ|
        ≤ ∑ i : Fin 3, |z s i.succ * deriv (deriv z) s i.succ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, r * ((240 * S.C_af / r ^ 2) * (deriv z s 0) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hzi : |z s i.succ| ≤ r := by
            simpa [r, spatialProj4] using vec3_abs_coord_le_norm (spatialProj4 (z s)) i
          exact mul_le_mul hzi (haccel_bd i) (abs_nonneg _) hr_pos.le
      _ = (720 * S.C_af / r) * (deriv z s 0) ^ 2 := by
          simp; field_simp [ne_of_gt hr_pos]; ring
      _ ≤ (3 / 10 : ℝ) * (deriv z s 0) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 10)]
          linarith
  have hvel_sq_sum : (98 / 100 : ℝ) * (deriv z s 0) ^ 2 ≤
      ∑ i : Fin 3, (deriv z s i.succ) ^ 2 := by
    have h1 := vec3_sum_coord_sq (spatialProj4 (deriv z s))
    have h2 : ∑ i : Fin 3, (deriv z s i.succ) ^ 2 = ‖spatialProj4 (deriv z s)‖ ^ 2 := by
      simpa [spatialProj4] using h1
    rw [h2]; exact hlo
  refine ⟨hfirst, ?_⟩
  rw [hd2_eq]
  have hsplit_sum :
      (∑ i : Fin 3, ((deriv z s i.succ) ^ 2 + z s i.succ * deriv (deriv z) s i.succ)) =
      (∑ i : Fin 3, (deriv z s i.succ) ^ 2) +
        (∑ i : Fin 3, z s i.succ * deriv (deriv z) s i.succ) := Finset.sum_add_distrib
  rw [hsplit_sum]
  have hlo_acc := (abs_le.mp hdot_accel_bd).1
  have hv0_sq_pos : 0 < (deriv z s 0) ^ 2 := sq_pos_of_pos hv0
  linarith

end SmoothStationaryVacuumDOC4

/-! ### 2B. Parallel-Transported 2D Null Screen, Two-Parameter Second Variation, and Flight-Time Non-Minimality -/

lemma withLp_symm_apply4_qh (f : Fin 4 → ℝ) (σ : Fin 4) :
    ((WithLp.equiv 2 (Fin 4 → ℝ)).symm f : Vec4) σ = f σ := rfl

/-- Coordinate covariant derivative `v'^σ + ∑_{α,ν} Γ^σ_{αν}(x) γ'^α v^ν` of a vector field
along a curve at basepoint `x` with curve velocity `γ'`, vector value `v`, and coordinate
derivative `v'`. -/
def covDerivCurveVec4 (g : Sym2Field4) (x γ' v v' : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    v' σ + ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g x σ α ν * γ' α * v ν

lemma covDerivCurveVec4_self_eq_covAccelVec4 (g : Sym2Field4) (x v a : Vec4) :
    covDerivCurveVec4 g x v v a = covAccelVec4 g x v a := rfl

lemma christoffel4_symm_qh {g : Sym2Field4} {x : Vec4}
    (hg_symm_nhds : ∀ᶠ z in 𝓝 x, (g z).IsSymm) (σ α ν : Fin 4) :
    christoffel4 g x σ α ν = christoffel4 g x σ ν α := by
  have hp : ∀ ρ : Fin 4, pderiv4 ρ (fun z => g z α ν) x = pderiv4 ρ (fun z => g z ν α) x := by
    intro ρ
    have hev : (fun z => g z α ν) =ᶠ[𝓝 x] (fun z => g z ν α) := by
      filter_upwards [hg_symm_nhds] with z hz
      have := congr_fun (congr_fun hz ν) α
      simpa [Matrix.transpose_apply] using this
    unfold pderiv4
    rw [hev.fderiv_eq]
  unfold christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hp ρ]
  ring

lemma g_sum_christoffel4_eq {g : Sym2Field4} {x : Vec4}
    (_hgs : (g x).IsSymm) (hdet : (g x).det ≠ 0) (τ α ν : Fin 4) :
    (∑ σ : Fin 4, g x τ σ * christoffel4 g x σ α ν) =
      (1 / 2 : ℝ) *
        (pderiv4 α (fun z => g z ν τ) x +
         pderiv4 ν (fun z => g z α τ) x -
         pderiv4 τ (fun z => g z α ν) x) := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hu
  have hrow : ∀ ρ : Fin 4, (∑ σ : Fin 4, g x τ σ * (g x)⁻¹ σ ρ) = if τ = ρ then 1 else 0 := by
    intro ρ
    have := congr_fun (congr_fun hmul τ) ρ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  unfold christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel
  calc (∑ σ : Fin 4, g x τ σ *
          ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
            (pderiv4 α (fun z => g z ν ρ) x +
             pderiv4 ν (fun z => g z α ρ) x -
             pderiv4 ρ (fun z => g z α ν) x)))
      = ∑ σ : Fin 4, ∑ ρ : Fin 4,
          (g x τ σ * (g x)⁻¹ σ ρ) *
            ((1 / 2 : ℝ) *
              (pderiv4 α (fun z => g z ν ρ) x +
               pderiv4 ν (fun z => g z α ρ) x -
               pderiv4 ρ (fun z => g z α ν) x)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => by ring
    _ = ∑ ρ : Fin 4, (∑ σ : Fin 4, g x τ σ * (g x)⁻¹ σ ρ) *
          ((1 / 2 : ℝ) *
            (pderiv4 α (fun z => g z ν ρ) x +
             pderiv4 ν (fun z => g z α ρ) x -
             pderiv4 ρ (fun z => g z α ν) x)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul]
    _ = _ := by simp [hrow]

/-- Metric compatibility of `covDerivCurveVec4` along any differentiable curve `γ : ℝ → Vec4`. -/
lemma hasDerivAt_bilinForm4_covDerivCurveVec4
    {g : Sym2Field4} {γ V W : ℝ → Vec4} {γ' V' W' : Vec4} {s : ℝ}
    (hgs_at : (g (γ s)).IsSymm)
    (hdet_at : (g (γ s)).det ≠ 0)
    (hg_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => g z μ ν) (γ s))
    (hg_symm_nhds : ∀ᶠ z in 𝓝 (γ s), (g z).IsSymm)
    (hγ : HasDerivAt γ γ' s)
    (hV : HasDerivAt V V' s)
    (hW : HasDerivAt W W' s) :
    HasDerivAt (fun u => bilinForm4 (g (γ u)) (V u) (W u))
      (bilinForm4 (g (γ s)) (covDerivCurveVec4 g (γ s) γ' (V s) V') (W s) +
       bilinForm4 (g (γ s)) (V s) (covDerivCurveVec4 g (γ s) γ' (W s) W')) s := by
  have hpderiv_symm : ∀ α μ ν : Fin 4,
      pderiv4 α (fun z => g z μ ν) (γ s) = pderiv4 α (fun z => g z ν μ) (γ s) := by
    intro α μ ν
    have hev : (fun z => g z μ ν) =ᶠ[𝓝 (γ s)] (fun z => g z ν μ) := by
      filter_upwards [hg_symm_nhds] with z hz
      have := congr_fun (congr_fun hz ν) μ
      simpa [Matrix.transpose_apply] using this
    unfold pderiv4
    rw [hev.fderiv_eq]
  have hgs_entry : ∀ μ ν : Fin 4, g (γ s) μ ν = g (γ s) ν μ := by
    intro μ ν
    have := congr_fun (congr_fun hgs_at ν) μ
    simpa [Matrix.transpose_apply] using this
  unfold bilinForm4
  have hterm : ∀ μ ν : Fin 4,
      HasDerivAt (fun u => g (γ u) μ ν * V u μ * W u ν)
        ((∑ α : Fin 4, γ' α * pderiv4 α (fun z => g z μ ν) (γ s)) * V s μ * W s ν +
          g (γ s) μ ν * V' μ * W s ν +
          g (γ s) μ ν * V s μ * W' ν) s := by
    intro μ ν
    have hg_u : HasDerivAt (fun u => g (γ u) μ ν)
        (∑ α : Fin 4, γ' α * pderiv4 α (fun z => g z μ ν) (γ s)) s := by
      have h1 := (hg_diff μ ν).hasFDerivAt.comp_hasDerivAt s hγ
      rwa [fderiv_apply_eq_sum_pderiv4_qh (hg_diff μ ν) γ'] at h1
    have hVu : HasDerivAt (fun u => V u μ) (V' μ) s := (vec4_hasDerivAt_iff_coords.mp hV) μ
    have hWu : HasDerivAt (fun u => W u ν) (W' ν) s := (vec4_hasDerivAt_iff_coords.mp hW) ν
    exact ((hg_u.fun_mul hVu).fun_mul hWu).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun u => ∑ μ : Fin 4, ∑ ν : Fin 4, g (γ u) μ ν * V u μ * W u ν)
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((∑ α : Fin 4, γ' α * pderiv4 α (fun z => g z μ ν) (γ s)) * V s μ * W s ν +
          g (γ s) μ ν * V' μ * W s ν +
          g (γ s) μ ν * V s μ * W' ν)) s := by
    have hfn : (fun u => ∑ μ : Fin 4, ∑ ν : Fin 4, g (γ u) μ ν * V u μ * W u ν) =
        ∑ μ ∈ (Finset.univ : Finset (Fin 4)),
          ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
            fun u => g (γ u) μ ν * V u μ * W u ν := by
      funext u; simp only [Finset.sum_apply]
    rw [hfn]
    exact HasDerivAt.sum fun μ _ => HasDerivAt.sum fun ν _ => hterm μ ν
  refine hsum.congr_deriv ?_
  have h1 : ∀ ν α μ : Fin 4,
      (∑ σ : Fin 4, g (γ s) σ ν * christoffel4 g (γ s) σ α μ) =
      (1 / 2 : ℝ) *
        (pderiv4 α (fun z => g z μ ν) (γ s) +
         pderiv4 μ (fun z => g z α ν) (γ s) -
         pderiv4 ν (fun z => g z α μ) (γ s)) := by
    intro ν α μ
    have hsym_sum :
        (∑ σ : Fin 4, g (γ s) σ ν * christoffel4 g (γ s) σ α μ) =
        ∑ σ : Fin 4, g (γ s) ν σ * christoffel4 g (γ s) σ α μ :=
      Finset.sum_congr rfl fun σ _ => by rw [hgs_entry σ ν]
    rw [hsym_sum, g_sum_christoffel4_eq hgs_at hdet_at ν α μ]
  have h2 : ∀ μ α ν : Fin 4,
      (∑ σ : Fin 4, g (γ s) μ σ * christoffel4 g (γ s) σ α ν) =
      (1 / 2 : ℝ) *
        (pderiv4 α (fun z => g z μ ν) (γ s) +
         pderiv4 ν (fun z => g z α μ) (γ s) -
         pderiv4 μ (fun z => g z α ν) (γ s)) := by
    intro μ α ν
    rw [g_sum_christoffel4_eq hgs_at hdet_at μ α ν, hpderiv_symm α ν μ]
  unfold covDerivCurveVec4
  simp_rw [withLp_symm_apply4_qh]
  have hleft_chr :
      (∑ σ : Fin 4, ∑ ν : Fin 4,
        g (γ s) σ ν * (∑ α : Fin 4, ∑ μ : Fin 4,
          christoffel4 g (γ s) σ α μ * γ' α * V s μ) * W s ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
        ((1 / 2 : ℝ) *
          (pderiv4 α (fun z => g z μ ν) (γ s) +
           pderiv4 μ (fun z => g z α ν) (γ s) -
           pderiv4 ν (fun z => g z α μ) (γ s))) * γ' α * V s μ * W s ν := by
    calc (∑ σ : Fin 4, ∑ ν : Fin 4,
            g (γ s) σ ν * (∑ α : Fin 4, ∑ μ : Fin 4,
              christoffel4 g (γ s) σ α μ * γ' α * V s μ) * W s ν)
        = ∑ ν : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4,
            (g (γ s) σ ν * christoffel4 g (γ s) σ α μ) * (γ' α * V s μ * W s ν) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => by ring
      _ = ∑ ν : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4,
            (∑ σ : Fin 4, g (γ s) σ ν * christoffel4 g (γ s) σ α μ) *
              (γ' α * V s μ * W s ν) := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => by rw [Finset.sum_mul]
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            (∑ σ : Fin 4, g (γ s) σ ν * christoffel4 g (γ s) σ α μ) *
              γ' α * V s μ * W s ν := by
            calc (∑ ν : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4,
                    (∑ σ : Fin 4, g (γ s) σ ν * christoffel4 g (γ s) σ α μ) *
                      (γ' α * V s μ * W s ν))
                = ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
                    (∑ σ : Fin 4, g (γ s) σ ν * christoffel4 g (γ s) σ α μ) *
                      γ' α * V s μ * W s ν := by
                    refine Finset.sum_congr rfl fun ν _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun μ _ =>
                      Finset.sum_congr rfl fun α _ => by ring
              _ = _ := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun μ _ =>
              Finset.sum_congr rfl fun ν _ =>
                Finset.sum_congr rfl fun α _ => by rw [h1 ν α μ]
  have hright_chr :
      (∑ μ : Fin 4, ∑ σ : Fin 4,
        g (γ s) μ σ * V s μ * (∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (γ s) σ α ν * γ' α * W s ν)) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
        ((1 / 2 : ℝ) *
          (pderiv4 α (fun z => g z μ ν) (γ s) +
           pderiv4 ν (fun z => g z α μ) (γ s) -
           pderiv4 μ (fun z => g z α ν) (γ s))) * γ' α * V s μ * W s ν := by
    calc (∑ μ : Fin 4, ∑ σ : Fin 4,
            g (γ s) μ σ * V s μ * (∑ α : Fin 4, ∑ ν : Fin 4,
              christoffel4 g (γ s) σ α ν * γ' α * W s ν))
        = ∑ μ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
            (g (γ s) μ σ * christoffel4 g (γ s) σ α ν) * (γ' α * V s μ * W s ν) := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            (∑ σ : Fin 4, g (γ s) μ σ * christoffel4 g (γ s) σ α ν) *
              γ' α * V s μ * W s ν := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            calc (∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
                    (g (γ s) μ σ * christoffel4 g (γ s) σ α ν) * (γ' α * V s μ * W s ν))
                = ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
                    (g (γ s) μ σ * christoffel4 g (γ s) σ α ν) * (γ' α * V s μ * W s ν) :=
                    Finset.sum_comm
              _ = ∑ α : Fin 4, ∑ ν : Fin 4,
                    (∑ σ : Fin 4, g (γ s) μ σ * christoffel4 g (γ s) σ α ν) *
                      (γ' α * V s μ * W s ν) := by
                    refine Finset.sum_congr rfl fun α _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun ν _ => by rw [Finset.sum_mul]
              _ = _ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun ν _ =>
                      Finset.sum_congr rfl fun α _ => by ring
      _ = _ := by
            refine Finset.sum_congr rfl fun μ _ =>
              Finset.sum_congr rfl fun ν _ =>
                Finset.sum_congr rfl fun α _ => by rw [h2 μ α ν]
  have hexp1 :
      (∑ σ : Fin 4, ∑ ν : Fin 4,
        g (γ s) σ ν *
          (V' σ + ∑ α : Fin 4, ∑ μ : Fin 4,
            christoffel4 g (γ s) σ α μ * γ' α * V s μ) * W s ν) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, g (γ s) μ ν * V' μ * W s ν) +
      (∑ σ : Fin 4, ∑ ν : Fin 4,
        g (γ s) σ ν * (∑ α : Fin 4, ∑ μ : Fin 4,
          christoffel4 g (γ s) σ α μ * γ' α * V s μ) * W s ν) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring
  have hexp2 :
      (∑ μ : Fin 4, ∑ σ : Fin 4,
        g (γ s) μ σ * V s μ *
          (W' σ + ∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (γ s) σ α ν * γ' α * W s ν)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, g (γ s) μ ν * V s μ * W' ν) +
      (∑ μ : Fin 4, ∑ σ : Fin 4,
        g (γ s) μ σ * V s μ * (∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g (γ s) σ α ν * γ' α * W s ν)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hexp1, hexp2, hleft_chr, hright_chr]
  calc (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ α : Fin 4, γ' α * pderiv4 α (fun z => g z μ ν) (γ s)) * V s μ * W s ν +
            g (γ s) μ ν * V' μ * W s ν +
            g (γ s) μ ν * V s μ * W' ν))
      = (∑ μ : Fin 4, ∑ ν : Fin 4,
          (∑ α : Fin 4, γ' α * pderiv4 α (fun z => g z μ ν) (γ s) * V s μ * W s ν)) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, g (γ s) μ ν * V' μ * W s ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, g (γ s) μ ν * V s μ * W' ν) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
    _ = _ := by
          have hchr_add :
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                ((1 / 2 : ℝ) *
                  (pderiv4 α (fun z => g z μ ν) (γ s) +
                   pderiv4 μ (fun z => g z α ν) (γ s) -
                   pderiv4 ν (fun z => g z α μ) (γ s))) * γ' α * V s μ * W s ν) +
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                ((1 / 2 : ℝ) *
                  (pderiv4 α (fun z => g z μ ν) (γ s) +
                   pderiv4 ν (fun z => g z α μ) (γ s) -
                   pderiv4 μ (fun z => g z α ν) (γ s))) * γ' α * V s μ * W s ν) =
              ∑ μ : Fin 4, ∑ ν : Fin 4,
                (∑ α : Fin 4, γ' α * pderiv4 α (fun z => g z μ ν) (γ s) * V s μ * W s ν) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ => by ring
          linarith

/-- Bootstrap `C^∞` smoothness on an open interval `I ⊆ (a, b)` for any `Vec4` curve `e`
satisfying a smooth linear ODE `HasDerivAt e (linOp s (e s)) s` on `I`. -/
lemma contDiffOn_infty_vec4_of_linear_ode
    {a b : ℝ} {I : Set ℝ} (hI_open : IsOpen I) (hI_sub : I ⊆ Ioo a b)
    {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => A s σ ν) (Ioo a b))
    {e : ℝ → Vec4}
    (he_deriv : ∀ s ∈ I,
      HasDerivAt e (∑ σ : Fin 4, (∑ ν : Fin 4, A s σ ν * e s ν) • basisVec4 σ) s) :
    ContDiffOn ℝ (⊤ : ℕ∞) e I := by
  let linOp : ℝ → Vec4 → Vec4 := fun s x =>
    ∑ σ : Fin 4, (∑ ν : Fin 4, A s σ ν * x ν) • basisVec4 σ
  have he_cd_nat : ∀ m : ℕ, ContDiffOn ℝ m e I := by
    intro m
    induction m with
    | zero =>
        rw [Nat.cast_zero, contDiffOn_zero]
        exact fun s hs => (he_deriv s hs).continuousAt.continuousWithinAt
    | succ m ih =>
        intro s hs
        apply ContDiffAt.contDiffWithinAt
        have hcast : ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 := by norm_cast
        rw [hcast, contDiffAt_succ_iff_hasFDerivAt]
        let L := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Vec4) :
          Vec4 →L[ℝ] (ℝ →L[ℝ] Vec4))
        refine ⟨fun u => L (linOp u (e u)),
          ⟨I, hI_open.mem_nhds hs, fun u hu => (he_deriv u hu).hasFDerivAt⟩, ?_⟩
        have hlin_cd_m : ContDiffOn ℝ m (fun u => linOp u (e u)) I := by
          dsimp [linOp]
          refine ContDiffOn.sum fun σ _ => ?_
          have hsum_m : ContDiffOn ℝ m (fun u => ∑ ν : Fin 4, A u σ ν * e u ν) I := by
            refine ContDiffOn.sum fun ν _ => ?_
            have hAm : ContDiffOn ℝ m (fun u => A u σ ν) I :=
              ((hA σ ν).mono hI_sub).of_le (by simp)
            have hem : ContDiffOn ℝ m (fun u => e u ν) I :=
              (vec4CoordCLM ν).contDiff.comp_contDiffOn ih
            exact hAm.mul hem
          exact hsum_m.smul (contDiffOn_const (c := basisVec4 σ))
        exact L.contDiff.contDiffAt.comp s (hlin_cd_m.contDiffAt (hI_open.mem_nhds hs))
  exact contDiffOn_infty.mpr he_cd_nat

set_option maxHeartbeats 400000 in
/-- Global smooth solution on `(-δ, 1 + δ) ⊆ (a, b)` of any smooth time-dependent linear ODE
`e'(s)^σ = ∑_ν A(s)_{σν} e(s)^ν` with initial value `e(0) = v₀`, constructed by scaling initial
vectors into `TruthMines.Core.Analysis.ODE.exists_localFlow` on overlapping subintervals. -/
lemma exists_linear_ode_on_open_cover_unit4
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => A s σ ν) (Ioo a b))
    (v₀ : Vec4) :
    ∃ (δ : ℝ) (e : ℝ → Vec4),
      0 < δ ∧ a < -δ ∧ 1 + δ < b ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e (Ioo (-δ) (1 + δ)) ∧
      e 0 = v₀ ∧
      (∀ s ∈ Ioo (-δ) (1 + δ), ∀ σ : Fin 4,
        HasDerivAt (fun u => e u σ) (∑ ν : Fin 4, A s σ ν * e s ν) s) := by
  let linOp : ℝ → Vec4 → Vec4 := fun s x =>
    ∑ σ : Fin 4, (∑ ν : Fin 4, A s σ ν * x ν) • basisVec4 σ
  have hlin_coord : ∀ s : ℝ, ∀ x : Vec4, ∀ σ : Fin 4,
      linOp s x σ = ∑ ν : Fin 4, A s σ ν * x ν := by
    intro s x σ
    dsimp [linOp]
    change (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ))
      (∑ τ : Fin 4, (∑ ν : Fin 4, A s τ ν * x ν) • basisVec4 τ) σ = _
    rw [map_sum]; simp [basisVec4_coord_ite]
  have hlin_smul : ∀ (s c : ℝ) (x : Vec4), linOp s (c • x) = c • linOp s x := by
    intro s c x; ext σ
    rw [hlin_coord]
    change ∑ ν : Fin 4, A s σ ν * (c * x ν) = c * linOp s x σ
    rw [hlin_coord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  let U : Set (ℝ × Vec4 × ℝ) := Ioo a b ×ˢ (Set.univ : Set Vec4) ×ˢ (Set.univ : Set ℝ)
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_univ.prod isOpen_univ)
  let vField : ℝ × Vec4 × ℝ → Vec4 := fun q => linOp q.1 q.2.1
  have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) vField U := by
    dsimp [vField, linOp]
    refine ContDiffOn.sum fun σ _ => ?_
    have hsum_σ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Vec4 × ℝ => ∑ ν : Fin 4, A q.1 σ ν * q.2.1 ν) U := by
      refine ContDiffOn.sum fun ν _ => ?_
      have hA_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 × ℝ => A q.1 σ ν) U :=
        (hA σ ν).comp contDiff_fst.contDiffOn (fun q hq => hq.1)
      have hx_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 × ℝ => q.2.1 ν) U :=
        ((vec4CoordCLM ν).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
      exact hA_comp.mul hx_comp
    exact hsum_σ.smul (contDiffOn_const (c := basisVec4 σ))
  have hv_cd1 : ContDiffOn ℝ 1 vField U := hv_cd.of_le (by simp)
  let Up : Set (ℝ × Vec4) := Ioo a b ×ˢ (Set.univ : Set Vec4)
  have hUp : IsOpen Up := isOpen_Ioo.prod isOpen_univ
  let vp : ℝ × Vec4 → Vec4 := fun q => linOp q.1 q.2
  have hvp_cd1 : ContDiffOn ℝ 1 vp Up :=
    hv_cd1.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := (0 : ℝ))))).contDiffOn
      (fun q hq => ⟨hq.1, trivial, trivial⟩)
  -- Local linear propagator at every `t ∈ Icc 0 1` defined globally on `Vec4` by scaling
  have hloc : ∀ t : Icc (0 : ℝ) 1,
      ∃ (ε : ℝ) (Ψ : ℝ → ℝ → Vec4 → Vec4),
        0 < ε ∧ Ioo (t.1 - ε) (t.1 + ε) ⊆ Ioo a b ∧
        (∀ s₁ ∈ Ioo (t.1 - ε) (t.1 + ε), ∀ x : Vec4, Ψ s₁ s₁ x = x) ∧
        (∀ s ∈ Ioo (t.1 - ε) (t.1 + ε), ∀ s₁ ∈ Ioo (t.1 - ε) (t.1 + ε), ∀ x : Vec4,
          HasDerivAt (fun u => Ψ u s₁ x) (linOp s (Ψ s s₁ x)) s) := by
    intro t
    have ht_ab : t.1 ∈ Ioo a b := ⟨lt_of_lt_of_le ha t.2.1, lt_of_le_of_lt t.2.2 hb⟩
    obtain ⟨Φ, _, _, _⟩ :=
      TruthMines.Core.Analysis.ODE.exists_localFlow hU hv_cd1 (t₀ := t.1)
        (x₀ := (0 : Vec4)) (p₀ := (0 : ℝ)) ⟨ht_ab, trivial, trivial⟩
    let ε : ℝ := min Φ.timeRadius (min (t.1 - a) (b - t.1))
    have hε_pos : 0 < ε :=
      lt_min Φ.timeRadius_pos (lt_min (sub_pos.mpr ht_ab.1) (sub_pos.mpr ht_ab.2))
    have hsub_Φ : Ioo (t.1 - ε) (t.1 + ε) ⊆ Ioo (t.1 - Φ.timeRadius) (t.1 + Φ.timeRadius) :=
      Ioo_subset_Ioo (by linarith [min_le_left Φ.timeRadius (min (t.1 - a) (b - t.1))])
        (by linarith [min_le_left Φ.timeRadius (min (t.1 - a) (b - t.1))])
    have hsub_ab : Ioo (t.1 - ε) (t.1 + ε) ⊆ Ioo a b := by
      have h1 : ε ≤ t.1 - a := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : ε ≤ b - t.1 := (min_le_right _ _).trans (min_le_right _ _)
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    let r : ℝ := Φ.xRadius
    have hr_pos : 0 < r := Φ.xRadius_pos
    let scaleOf : Vec4 → ℝ := fun x => (r / 2) / (‖x‖ + 1)
    have hscale_pos : ∀ x : Vec4, 0 < scaleOf x :=
      fun x => div_pos (half_pos hr_pos) (by positivity)
    have hscale_ball : ∀ x : Vec4, scaleOf x • x ∈ ball (0 : Vec4) r := by
      intro x
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hscale_pos x)]
      dsimp [scaleOf]
      have h1 : ‖x‖ / (‖x‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      calc ((r / 2) / (‖x‖ + 1)) * ‖x‖
          = (r / 2) * (‖x‖ / (‖x‖ + 1)) := by ring
        _ < (r / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hr_pos)
        _ < r := by linarith
    have hp0 : (0 : ℝ) ∈ ball (0 : ℝ) Φ.pRadius := mem_ball_self Φ.pRadius_pos
    let Ψ : ℝ → ℝ → Vec4 → Vec4 := fun s s₁ x =>
      (scaleOf x)⁻¹ • Φ.flow s s₁ (scaleOf x • x) 0
    refine ⟨ε, Ψ, hε_pos, hsub_ab, ?_, ?_⟩
    · intro s₁ hs₁ x
      dsimp [Ψ]
      rw [Φ.flow_init (hsub_Φ hs₁) (hscale_ball x) hp0,
        inv_smul_smul₀ (ne_of_gt (hscale_pos x))]
    · intro s hs s₁ hs₁ x
      dsimp [Ψ]
      have hd := (Φ.hasDerivAt_flow (hsub_Φ hs) (hsub_Φ hs₁) (hscale_ball x) hp0).const_smul
        (scaleOf x)⁻¹
      dsimp [vField] at hd
      rwa [← hlin_smul] at hd
  choose ε_c Ψ_c hε_c hsub_c hinit_c hderiv_c using hloc
  -- Finite open subcover of `Icc 0 1` by balls `Ioo (t - ε/3) (t + ε/3)`
  obtain ⟨fin, hfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (0 : ℝ) 1 => Ioo (t.1 - ε_c t / 3) (t.1 + ε_c t / 3))
    (fun _ => isOpen_Ioo)
    (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, by
      have hpos : 0 < ε_c ⟨t, ht⟩ := hε_c ⟨t, ht⟩
      exact ⟨by linarith, by linarith⟩⟩)
  have hfin_ne : fin.Nonempty := by
    have h0 := hfin ⟨le_rfl, zero_le_one⟩
    rw [mem_iUnion] at h0
    rcases h0 with ⟨t, ht⟩
    rw [mem_iUnion] at ht
    exact ⟨t, ht.1⟩
  let ε_min : ℝ := fin.inf' hfin_ne (fun t => ε_c t / 3)
  have hε_min_pos : 0 < ε_min := by
    rw [Finset.lt_inf'_iff]
    intro t _; linarith [hε_c t]
  have hε_min_le : ∀ t ∈ fin, ε_min ≤ ε_c t / 3 :=
    fun t ht => Finset.inf'_le (fun u => ε_c u / 3) ht
  let stepBound : ℝ := min ε_min (min (-a / 3) ((b - 1) / 3))
  have hstep_pos : 0 < stepBound :=
    lt_min hε_min_pos (lt_min (by linarith) (by linarith))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / stepBound)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let Δ : ℝ := 1 / ((N : ℝ) + 1)
  have hΔ_pos : 0 < Δ := div_pos one_pos hN1_pos
  have hΔ_lt_step : Δ < stepBound := by
    dsimp [Δ]
    rw [div_lt_iff₀ hN1_pos]
    have h1 : 1 / stepBound < (N : ℝ) + 1 := by linarith
    have h2 := (div_lt_iff₀ hstep_pos).mp h1
    linarith
  have hΔ_lt_ε : Δ < ε_min := lt_of_lt_of_le hΔ_lt_step (min_le_left _ _)
  have ha_Δ : a < -Δ := by
    have : Δ < -a / 3 := lt_of_lt_of_le hΔ_lt_step ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hb_Δ : 1 + Δ < b := by
    have : Δ < (b - 1) / 3 := lt_of_lt_of_le hΔ_lt_step ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  -- Grid points `τ k = k * Δ` for `k ≤ N + 1` lie in `Icc 0 1`, and `J k = ((k - 2)Δ, (k + 2)Δ)`
  let τ : ℕ → ℝ := fun k => (k : ℝ) * Δ
  let J : ℕ → Set ℝ := fun k => Ioo (((k : ℝ) - 2) * Δ) (((k : ℝ) + 2) * Δ)
  have hgrid_cover : ∀ k ≤ N + 1,
      ∃ t ∈ fin, J k ⊆ Ioo (t.1 - ε_c t) (t.1 + ε_c t) := by
    intro k hk
    have hτ_mem : τ k ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le, ?_⟩
      dsimp [τ, Δ]
      rw [mul_one_div, div_le_one hN1_pos]
      exact_mod_cast hk
    have hcov := hfin hτ_mem
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨t, ht_fin, ht_mem⟩ := hcov
    refine ⟨t, ht_fin, fun s hs => ?_⟩
    have hle := hε_min_le t ht_fin
    have h1 : (k : ℝ) * Δ - 2 * Δ < s := by linarith [hs.1]
    have h2 : s < (k : ℝ) * Δ + 2 * Δ := by linarith [hs.2]
    dsimp [τ] at ht_mem
    exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  let idx : ℕ → Icc (0 : ℝ) 1 := fun k =>
    if hk : k ≤ N + 1 then (hgrid_cover k hk).choose else hfin_ne.choose
  have hJ_sub : ∀ k ≤ N + 1, J k ⊆ Ioo ((idx k).1 - ε_c (idx k)) ((idx k).1 + ε_c (idx k)) := by
    intro k hk
    dsimp [idx]; simp only [hk, ↓reduceDIte]
    exact (hgrid_cover k hk).choose_spec.2
  have hτ_in_J : ∀ k : ℕ, τ k ∈ J k := by
    intro k; dsimp [τ, J]; exact ⟨by linarith, by linarith⟩
  let w : ℕ → Vec4 := fun k =>
    Nat.rec v₀ (fun m wm => Ψ_c (idx m) (τ (m + 1)) (τ m) wm) k
  let eLoc : ℕ → ℝ → Vec4 := fun k s => Ψ_c (idx k) s (τ k) (w k)
  have heLoc_init : ∀ k ≤ N + 1, eLoc k (τ k) = w k := by
    intro k hk
    exact hinit_c (idx k) (τ k) (hJ_sub k hk (hτ_in_J k)) (w k)
  have heLoc_deriv : ∀ k ≤ N + 1, ∀ s ∈ J k,
      HasDerivAt (eLoc k) (linOp s (eLoc k s)) s := by
    intro k hk s hs
    exact hderiv_c (idx k) s (hJ_sub k hk hs) (τ k) (hJ_sub k hk (hτ_in_J k)) (w k)
  have hadj_eq : ∀ k ≤ N, EqOn (eLoc k) (eLoc (k + 1)) (J k ∩ J (k + 1)) := by
    intro k hk
    have hk1 : k ≤ N + 1 := Nat.le_succ_of_le hk
    have hk2 : k + 1 ≤ N + 1 := Nat.succ_le_succ hk
    have hinter : J k ∩ J (k + 1) = Ioo (((k : ℝ) - 1) * Δ) (((k : ℝ) + 2) * Δ) := by
      ext s; dsimp [J]; push_cast
      simp only [Set.mem_inter_iff, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨by linarith, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, ⟨by linarith, by linarith⟩⟩
    rw [hinter]
    have hτ1_mem : τ (k + 1) ∈ Ioo (((k : ℝ) - 1) * Δ) (((k : ℝ) + 2) * Δ) := by
      dsimp [τ]; push_cast; exact ⟨by linarith, by linarith⟩
    refine TruthMines.Core.Analysis.ODE.eqOn_of_hasDerivAt_Ioo hUp hvp_cd1 hτ1_mem ?_ ?_ ?_
    · intro s hs
      have hsJ : s ∈ J k := by rw [← hinter] at hs; exact hs.1
      exact ⟨heLoc_deriv k hk1 s hsJ, hsub_c (idx k) (hJ_sub k hk1 hsJ), trivial⟩
    · intro s hs
      have hsJ : s ∈ J (k + 1) := by rw [← hinter] at hs; exact hs.2
      exact ⟨heLoc_deriv (k + 1) hk2 s hsJ, hsub_c (idx (k + 1)) (hJ_sub (k + 1) hk2 hsJ), trivial⟩
    · exact (heLoc_init (k + 1) hk2).symm
  have hall_eq_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ N + 1 →
      ∀ s ∈ J k₁ ∩ J k₂, eLoc k₁ s = eLoc k₂ s := by
    intro k₁ k₂ hle hk₂
    induction k₂ with
    | zero =>
        have hk0 : k₁ = 0 := Nat.eq_zero_of_le_zero hle
        subst hk0; intro s _; rfl
    | succ m ih =>
        rcases eq_or_lt_of_le hle with rfl | hlt
        · intro s _; rfl
        · intro s hs
          have hkm : k₁ ≤ m := Nat.le_of_lt_succ hlt
          have hmN : m ≤ N := Nat.le_of_succ_le_succ hk₂
          have hs_Jm : s ∈ J m := by
            dsimp [J] at hs ⊢
            push_cast at hs
            have h1 : (k₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
            have h1Δ : (k₁ : ℝ) * Δ ≤ (m : ℝ) * Δ :=
              mul_le_mul_of_nonneg_right h1 hΔ_pos.le
            exact ⟨by linarith [hs.2.1], by linarith [hs.1.2, h1Δ]⟩
          exact (ih hkm (Nat.le_of_succ_le hk₂) s ⟨hs.1, hs_Jm⟩).trans
            (hadj_eq m hmN ⟨hs_Jm, hs.2⟩)
  have hall_eq : ∀ k₁ ≤ N + 1, ∀ k₂ ≤ N + 1, ∀ s ∈ J k₁ ∩ J k₂, eLoc k₁ s = eLoc k₂ s := by
    intro k₁ hk₁ k₂ hk₂ s hs
    rcases le_total k₁ k₂ with hle | hge
    · exact hall_eq_le hle hk₂ s hs
    · exact (hall_eq_le hge hk₁ s ⟨hs.2, hs.1⟩).symm
  let sel : ℝ → ℕ := fun s => min (N + 1) (Int.toNat ⌊s / Δ⌋)
  have hsel_le : ∀ s : ℝ, sel s ≤ N + 1 := fun s => min_le_left _ _
  have hsel_mem : ∀ s ∈ Ioo (-Δ) (1 + Δ), s ∈ J (sel s) := by
    intro s hs
    by_cases hs0 : s < 0
    · have hdiv_neg : s / Δ < 0 := div_neg_of_neg_of_pos hs0 hΔ_pos
      have hfl_neg : ⌊s / Δ⌋ < 0 := Int.floor_lt.mpr (by simpa using hdiv_neg)
      have hto0 : Int.toNat ⌊s / Δ⌋ = 0 := Int.toNat_of_nonpos hfl_neg.le
      have hsel0 : sel s = 0 := by dsimp [sel]; rw [hto0]; simp
      rw [hsel0]; dsimp [J]; push_cast; exact ⟨by linarith [hs.1], by linarith⟩
    · push Not at hs0
      have hfl_nn : 0 ≤ ⌊s / Δ⌋ := Int.floor_nonneg.mpr (div_nonneg hs0 hΔ_pos.le)
      have hNΔ : ((N : ℝ) + 1) * Δ = 1 := mul_one_div_cancel (ne_of_gt hN1_pos)
      by_cases hs1 : s < 1
      · have hdiv_lt : s / Δ < (N : ℝ) + 1 :=
          (div_lt_iff₀ hΔ_pos).mpr (by linarith [hNΔ])
        have hfl_lt : ⌊s / Δ⌋ < ((N + 1 : ℕ) : ℤ) := by
          rw [Int.floor_lt]; push_cast; exact hdiv_lt
        have hnat_lt : Int.toNat ⌊s / Δ⌋ < N + 1 := by
          have : (Int.toNat ⌊s / Δ⌋ : ℤ) < ((N + 1 : ℕ) : ℤ) := by
            rwa [Int.toNat_of_nonneg hfl_nn]
          exact_mod_cast this
        have hsel_eq : sel s = Int.toNat ⌊s / Δ⌋ := min_eq_right hnat_lt.le
        have hcast_eq : ((sel s : ℕ) : ℝ) = (⌊s / Δ⌋ : ℝ) := by
          rw [hsel_eq]
          have h1 : ((Int.toNat ⌊s / Δ⌋ : ℕ) : ℤ) = ⌊s / Δ⌋ := Int.toNat_of_nonneg hfl_nn
          exact_mod_cast h1
        have hlo := (le_div_iff₀ hΔ_pos).mp (Int.floor_le (s / Δ))
        have hhi := (div_lt_iff₀ hΔ_pos).mp (Int.lt_floor_add_one (s / Δ))
        dsimp [J]; rw [hcast_eq]
        exact ⟨by linarith, by linarith⟩
      · push Not at hs1
        have hdiv_ge : (N : ℝ) + 1 ≤ s / Δ :=
          (le_div_iff₀ hΔ_pos).mpr (by linarith [hNΔ])
        have hfl_ge : ((N + 1 : ℕ) : ℤ) ≤ ⌊s / Δ⌋ := by
          rw [Int.le_floor]; push_cast; exact hdiv_ge
        have hnat_ge : N + 1 ≤ Int.toNat ⌊s / Δ⌋ := by
          have : ((N + 1 : ℕ) : ℤ) ≤ (Int.toNat ⌊s / Δ⌋ : ℤ) := by
            rwa [Int.toNat_of_nonneg hfl_nn]
          exact_mod_cast this
        have hsel_eq : sel s = N + 1 := min_eq_left hnat_ge
        rw [hsel_eq]; dsimp [J]; push_cast
        exact ⟨by linarith [hs1, hNΔ], by linarith [hs.2, hNΔ]⟩
  let e : ℝ → Vec4 := fun s => eLoc (sel s) s
  have he_0 : e 0 = v₀ := by
    have h0_in : (0 : ℝ) ∈ Ioo (-Δ) (1 + Δ) := ⟨by linarith, by linarith⟩
    have hτ0 : τ 0 = 0 := by dsimp [τ]; ring
    have h0_J0 : (0 : ℝ) ∈ J 0 := by rw [← hτ0]; exact hτ_in_J 0
    have h0_eq : e 0 = eLoc 0 0 :=
      hall_eq (sel 0) (hsel_le 0) 0 (Nat.zero_le _) 0 ⟨hsel_mem 0 h0_in, h0_J0⟩
    have hinit0 : eLoc 0 (τ 0) = w 0 := heLoc_init 0 (Nat.zero_le _)
    have hw0 : w 0 = v₀ := rfl
    rw [hτ0, hw0] at hinit0
    exact h0_eq.trans hinit0
  have he_deriv_vec : ∀ s ∈ Ioo (-Δ) (1 + Δ), HasDerivAt e (linOp s (e s)) s := by
    intro s hs
    let k := sel s
    have hk : k ≤ N + 1 := hsel_le s
    have hsJk : s ∈ J k := hsel_mem s hs
    have hev : e =ᶠ[𝓝 s] eLoc k := by
      filter_upwards [(isOpen_Ioo.inter isOpen_Ioo).mem_nhds ⟨hs, hsJk⟩] with u hu
      exact hall_eq (sel u) (hsel_le u) k hk u ⟨hsel_mem u hu.1, hu.2⟩
    have hek_s : e s = eLoc k s := rfl
    rw [hek_s]
    exact (heLoc_deriv k hk s hsJk).congr_of_eventuallyEq hev
  have he_deriv_coord : ∀ s ∈ Ioo (-Δ) (1 + Δ), ∀ σ : Fin 4,
      HasDerivAt (fun u => e u σ) (∑ ν : Fin 4, A s σ ν * e s ν) s := by
    intro s hs σ
    have h1 := (vec4_hasDerivAt_iff_coords.mp (he_deriv_vec s hs)) σ
    rwa [hlin_coord] at h1
  have hI_sub_ab : Ioo (-Δ) (1 + Δ) ⊆ Ioo a b :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  exact ⟨Δ, e, hΔ_pos, ha_Δ, hb_Δ,
    contDiffOn_infty_vec4_of_linear_ode isOpen_Ioo hI_sub_ab hA he_deriv_vec,
    he_0, he_deriv_coord⟩

/-- **Parallel Transport Along a Smooth Curve on `[0, 1]`**:
for any smooth Lorentzian metric `g` on an open set `E` and any smooth curve `γ : (a, b) → E`
(`a < 0`, `1 < b`), every initial vector `v₀ ∈ Vec4` at `γ 0` admits a smooth parallel-transported
vector field `e : (-δ, 1 + δ) → Vec4` with `e 0 = v₀` and `D_s e(s) = 0`. -/
lemma exists_parallel_transport_along_curve4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {γ : ℝ → Vec4} (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo a b))
    (hγ_maps : MapsTo γ (Ioo a b) E)
    (v₀ : Vec4) :
    ∃ (δ : ℝ) (e : ℝ → Vec4),
      0 < δ ∧ a < -δ ∧ 1 + δ < b ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e (Ioo (-δ) (1 + δ)) ∧
      e 0 = v₀ ∧
      (∀ s ∈ Ioo (-δ) (1 + δ),
        covDerivCurveVec4 g (γ s) (deriv γ s) (e s) (deriv e s) = 0) := by
  have hγ'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Ioo a b) := by
    have heq : EqOn (fun s => (fderiv ℝ γ s) (1 : ℝ)) (deriv γ) (Ioo a b) :=
      fun _ _ => rfl
    exact ((ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.comp_contDiffOn
      (hγ_sm.fderiv_of_isOpen isOpen_Ioo (m := (⊤ : ℕ∞)) (by simp))).congr heq
  have hdet_ne : ∀ x ∈ E, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_lor x hx).det_neg
  have hchr_sm : ∀ σ α ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g x σ α ν) E := by
    intro σ α ν
    exact contDiffOn_christoffel4 hE hg_sm hdet_ne σ α ν
  let A : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s =>
    Matrix.of fun σ ν => -∑ α : Fin 4, christoffel4 g (γ s) σ α ν * deriv γ s α
  have hA_sm : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => A s σ ν) (Ioo a b) := by
    intro σ ν
    dsimp [A]
    refine (ContDiffOn.sum fun α _ => ?_).neg
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => christoffel4 g (γ s) σ α ν) (Ioo a b) :=
      (hchr_sm σ α ν).comp hγ_sm hγ_maps
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => deriv γ s α) (Ioo a b) :=
      (vec4CoordCLM α).contDiff.comp_contDiffOn hγ'_sm
    exact h1.mul h2
  obtain ⟨δ, e, hδ_pos, ha_δ, hb_δ, he_sm, he_0, he_ode⟩ :=
    exists_linear_ode_on_open_cover_unit4 ha hb hA_sm v₀
  refine ⟨δ, e, hδ_pos, ha_δ, hb_δ, he_sm, he_0, ?_⟩
  intro s hs
  have he_diff : DifferentiableAt ℝ e s :=
    (((he_sm.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)).differentiableAt
      (one_ne_zero : (1 : ℕ∞ω) ≠ 0))
  ext σ
  change (covDerivCurveVec4 g (γ s) (deriv γ s) (e s) (deriv e s)) σ = 0
  unfold covDerivCurveVec4
  change deriv e s σ + ∑ α : Fin 4, ∑ ν : Fin 4,
    christoffel4 g (γ s) σ α ν * deriv γ s α * e s ν = 0
  rw [deriv_vec4_coord_eq he_diff σ, (he_ode s hs σ).deriv]
  dsimp [A]
  simp only [Fin.sum_univ_four]
  ring

/-- Parallel transport along `γ` preserves `bilinForm4 (g (γ s))` across `Ioo (-δ) (1 + δ)`. -/
lemma parallel_transport_preserves_bilinForm4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {δ : ℝ} (_hδ : 0 < δ)
    {γ e₁ e₂ : ℝ → Vec4}
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ) (1 + δ)))
    (hγ_maps : MapsTo γ (Ioo (-δ) (1 + δ)) E)
    (he₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) e₁ (Ioo (-δ) (1 + δ)))
    (he₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) e₂ (Ioo (-δ) (1 + δ)))
    (he₁_par : ∀ s ∈ Ioo (-δ) (1 + δ),
      covDerivCurveVec4 g (γ s) (deriv γ s) (e₁ s) (deriv e₁ s) = 0)
    (he₂_par : ∀ s ∈ Ioo (-δ) (1 + δ),
      covDerivCurveVec4 g (γ s) (deriv γ s) (e₂ s) (deriv e₂ s) = 0)
    {s : ℝ} (hs : s ∈ Ioo (-δ) (1 + δ)) :
    bilinForm4 (g (γ s)) (e₁ s) (e₂ s) = bilinForm4 (g (γ 0)) (e₁ 0) (e₂ 0) := by
  let f : ℝ → ℝ := fun u => bilinForm4 (g (γ u)) (e₁ u) (e₂ u)
  have hf_deriv : ∀ u ∈ Ioo (-δ) (1 + δ), HasDerivAt f 0 u := by
    intro u hu
    have hgu_E : γ u ∈ E := hγ_maps hu
    have hlor := hg_lor (γ u) hgu_E
    have hγ_d : HasDerivAt γ (deriv γ u) u :=
      (((hγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hu)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
    have he₁_d : HasDerivAt e₁ (deriv e₁ u) u :=
      (((he₁_sm.contDiffAt (isOpen_Ioo.mem_nhds hu)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
    have he₂_d : HasDerivAt e₂ (deriv e₂ u) u :=
      (((he₂_sm.contDiffAt (isOpen_Ioo.mem_nhds hu)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
    have hd := hasDerivAt_bilinForm4_covDerivCurveVec4 hlor.isSymm (ne_of_lt hlor.det_neg)
      (fun μ ν => (((hg_sm μ ν).contDiffAt (hE.mem_nhds hgu_E)).of_le (by simp)).differentiableAt
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0))
      (by filter_upwards [hE.mem_nhds hgu_E] with z hz; exact (hg_lor z hz).isSymm)
      hγ_d he₁_d he₂_d
    refine hd.congr_deriv ?_
    rw [he₁_par u hu, he₂_par u hu]
    unfold bilinForm4
    simp
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
  let a' : ℝ := min s 0
  let b' : ℝ := max s 0
  have hab' : a' ≤ b' := le_trans (min_le_left s 0) (le_max_left s 0)
  have hsub' : Icc a' b' ⊆ Ioo (-δ) (1 + δ) := by
    intro u hu
    have hlo : -δ < a' := lt_min hs.1 h0_mem.1
    have hhi : b' < 1 + δ := max_lt hs.2 h0_mem.2
    exact ⟨lt_of_lt_of_le hlo hu.1, lt_of_le_of_lt hu.2 hhi⟩
  have hf_cont : ContinuousOn f (Icc a' b') :=
    fun u hu => (hf_deriv u (hsub' hu)).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Icc a' b')) :=
    fun u hu => (hf_deriv u (hsub' (interior_subset hu))).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a' b') hf_cont hf_diff
    (fun u hu => by rw [(hf_deriv u (hsub' (interior_subset hu))).deriv])
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a' b') hf_cont hf_diff
    (fun u hu => by rw [(hf_deriv u (hsub' (interior_subset hu))).deriv])
  have hfa_eq_fb : f a' = f b' :=
    le_antisymm (hmono ⟨le_rfl, hab'⟩ ⟨hab', le_rfl⟩ hab')
      (hanti ⟨le_rfl, hab'⟩ ⟨hab', le_rfl⟩ hab')
  rcases le_total s 0 with hle | hge
  · have ha_s : a' = s := min_eq_left hle
    have hb_0 : b' = 0 := max_eq_right hle
    change f s = f 0
    rw [← ha_s, ← hb_0]
    exact hfa_eq_fb
  · have ha_0 : a' = 0 := min_eq_right hge
    have hb_s : b' = s := max_eq_left hge
    change f s = f 0
    rw [← hb_s, ← ha_0]
    exact hfa_eq_fb.symm

/-- Two-parameter endpoint-matched variation family
`Γ(u, s) = γ(s) + u • V(s) + (u²/2) • W(s) + (1 - s) • Δ₀(u) + s • Δ₁(u)`. -/
def twoParamVar4 (γ V W c₀ c₁ : ℝ → Vec4) (u s : ℝ) : Vec4 :=
  γ s + u • V s + (u ^ 2 / 2) • W s +
    (1 - s) • (c₀ u - γ 0 - u • V 0 - (u ^ 2 / 2) • W 0) +
    s • (c₁ u - γ 1 - u • V 1 - (u ^ 2 / 2) • W 1)

/-- Explicit `s`-velocity `∂_s Γ(u, s)` of `twoParamVar4`. -/
def twoParamVel4 (γ V W c₀ c₁ : ℝ → Vec4) (u s : ℝ) : Vec4 :=
  deriv γ s + u • deriv V s + (u ^ 2 / 2) • deriv W s -
    (c₀ u - γ 0 - u • V 0 - (u ^ 2 / 2) • W 0) +
    (c₁ u - γ 1 - u • V 1 - (u ^ 2 / 2) • W 1)

lemma twoParamVar4_at_s_zero (γ V W c₀ c₁ : ℝ → Vec4) (u : ℝ) :
    twoParamVar4 γ V W c₀ c₁ u 0 = c₀ u := by
  unfold twoParamVar4
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  abel

lemma twoParamVar4_at_s_one (γ V W c₀ c₁ : ℝ → Vec4) (u : ℝ) :
    twoParamVar4 γ V W c₀ c₁ u 1 = c₁ u := by
  unfold twoParamVar4
  simp only [sub_self, zero_smul, one_smul, add_zero]
  abel

lemma twoParamVar4_at_u_zero {γ V W c₀ c₁ : ℝ → Vec4}
    (hc₀ : c₀ 0 = γ 0) (hc₁ : c₁ 0 = γ 1) (s : ℝ) :
    twoParamVar4 γ V W c₀ c₁ 0 s = γ s := by
  unfold twoParamVar4
  rw [hc₀, hc₁]
  simp

lemma twoParamVel4_at_u_zero {γ V W c₀ c₁ : ℝ → Vec4}
    (hc₀ : c₀ 0 = γ 0) (hc₁ : c₁ 0 = γ 1) (s : ℝ) :
    twoParamVel4 γ V W c₀ c₁ 0 s = deriv γ s := by
  unfold twoParamVel4
  rw [hc₀, hc₁]
  simp

lemma hasDerivAt_twoParamVar4_s {γ V W c₀ c₁ : ℝ → Vec4} {u s : ℝ}
    (hγ : DifferentiableAt ℝ γ s)
    (hV : DifferentiableAt ℝ V s)
    (hW : DifferentiableAt ℝ W s) :
    HasDerivAt (fun τ => twoParamVar4 γ V W c₀ c₁ u τ)
      (twoParamVel4 γ V W c₀ c₁ u s) s := by
  rw [vec4_hasDerivAt_iff_coords]
  intro μ
  unfold twoParamVar4 twoParamVel4
  let d₀ : ℝ := (c₀ u - γ 0 - u • V 0 - (u ^ 2 / 2) • W 0) μ
  let d₁ : ℝ := (c₁ u - γ 1 - u • V 1 - (u ^ 2 / 2) • W 1) μ
  change HasDerivAt
    (fun τ : ℝ => γ τ μ + u * V τ μ + (u ^ 2 / 2) * W τ μ + (1 - τ) * d₀ + τ * d₁)
    (deriv γ s μ + u * deriv V s μ + (u ^ 2 / 2) * deriv W s μ - d₀ + d₁) s
  have hγμ := (vec4_hasDerivAt_iff_coords.mp hγ.hasDerivAt) μ
  have hVμ := ((vec4_hasDerivAt_iff_coords.mp hV.hasDerivAt) μ).const_mul u
  have hWμ := ((vec4_hasDerivAt_iff_coords.mp hW.hasDerivAt) μ).const_mul (u ^ 2 / 2)
  have hd0 : HasDerivAt (fun τ : ℝ => (1 - τ) * d₀) (-d₀) s :=
    (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).mul_const d₀).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun τ : ℝ => τ * d₁) d₁ s :=
    ((hasDerivAt_id' s).mul_const d₁).congr_deriv (by ring)
  exact (((hγμ.add hVμ).add hWμ).add hd0).add hd1

lemma contDiffAt_deriv_vec4_qh {f : ℝ → Vec4} {_t : ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f _t) :
    ContDiffAt ℝ (⊤ : ℕ∞) (deriv f) _t := by
  have heq : deriv f = fun u => (fderiv ℝ f u) (1 : ℝ) := funext fun _ => rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ Vec4 (1 : ℝ)).contDiff.contDiffAt.comp _t
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

lemma contDiffOn_deriv_vec4_qh {U : Set ℝ} (hU : IsOpen U) {f : ℝ → Vec4}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) U :=
  fun _t ht => (contDiffAt_deriv_vec4_qh (hf.contDiffAt (hU.mem_nhds ht))).contDiffWithinAt

lemma taylor2_rem_derivs_zero4 {c : ℝ → Vec4} {x₀ v₀ w₀ : Vec4}
    (hc_sm : ContDiffAt ℝ (⊤ : ℕ∞) c 0)
    (hc0 : c 0 = x₀) (hdc0 : deriv c 0 = v₀) (hddc0 : deriv (deriv c) 0 = w₀) :
    let Δ : ℝ → Vec4 := fun u => c u - x₀ - u • v₀ - (u ^ 2 / 2) • w₀
    ContDiffAt ℝ (⊤ : ℕ∞) Δ 0 ∧
    Δ 0 = 0 ∧
    deriv Δ 0 = 0 ∧
    deriv (deriv Δ) 0 = 0 := by
  intro Δ
  have hΔ_sm : ContDiffAt ℝ (⊤ : ℕ∞) Δ 0 := by
    dsimp [Δ]
    have hid0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => u) 0 := contDiffAt_id
    have hu1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => u • v₀) 0 :=
      hid0.smul (contDiffAt_const (c := v₀))
    have hu2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => (u ^ 2 / 2) • w₀) 0 :=
      ((hid0.pow 2).div_const 2).smul (contDiffAt_const (c := w₀))
    exact ((hc_sm.sub (contDiffAt_const (c := x₀))).sub hu1).sub hu2
  have hΔ0 : Δ 0 = 0 := by dsimp [Δ]; rw [hc0]; simp
  have hΔ_hd : ∀ u : ℝ, DifferentiableAt ℝ c u →
      HasDerivAt Δ (deriv c u - v₀ - u • w₀) u := by
    intro u hcu
    rw [vec4_hasDerivAt_iff_coords]
    intro μ
    dsimp [Δ]
    change HasDerivAt (fun τ : ℝ => c τ μ - x₀ μ - τ * v₀ μ - (τ ^ 2 / 2) * w₀ μ)
      (deriv c u μ - v₀ μ - u * w₀ μ) u
    have hcμ := (vec4_hasDerivAt_iff_coords.mp hcu.hasDerivAt) μ
    have h1 : HasDerivAt (fun τ : ℝ => τ * v₀ μ) (v₀ μ) u :=
      ((hasDerivAt_id' u).mul_const (v₀ μ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ : ℝ => (τ ^ 2 / 2) * w₀ μ) (u * w₀ μ) u := by
      have hp : HasDerivAt (fun τ : ℝ => τ * τ) (u + u) u :=
        ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).congr_deriv (by ring)
      have hfn : (fun τ : ℝ => (τ ^ 2 / 2) * w₀ μ) =
          fun τ : ℝ => ((τ * τ) / 2) * w₀ μ := funext fun τ => by ring
      rw [hfn]
      exact ((hp.div_const 2).mul_const (w₀ μ)).congr_deriv (by ring)
    exact ((hcμ.sub_const (x₀ μ)).sub h1).sub h2
  have hc_d0 : DifferentiableAt ℝ c 0 :=
    (hc_sm.of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hdΔ0 : deriv Δ 0 = 0 := by
    rw [(hΔ_hd 0 hc_d0).deriv, hdc0]; simp
  have hev_d1 : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ c u := by
    filter_upwards [(hc_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).eventually (by simp)] with u hu
    exact hu.differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hev_deriv : deriv Δ =ᶠ[𝓝 (0 : ℝ)] fun u => deriv c u - v₀ - u • w₀ := by
    filter_upwards [hev_d1] with u hcu
    exact (hΔ_hd u hcu).deriv
  have hc'_d0 : HasDerivAt (deriv c) w₀ 0 := by
    rw [← hddc0]
    exact (((contDiffAt_deriv_vec4_qh hc_sm).of_le (by simp)).differentiableAt
      (one_ne_zero : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  have hd2_rhs : HasDerivAt (fun u => deriv c u - v₀ - u • w₀) 0 0 := by
    rw [vec4_hasDerivAt_iff_coords]
    intro μ
    change HasDerivAt (fun u : ℝ => deriv c u μ - v₀ μ - u * w₀ μ) 0 0
    have hc'μ := (vec4_hasDerivAt_iff_coords.mp hc'_d0) μ
    have h1 : HasDerivAt (fun u : ℝ => u * w₀ μ) (w₀ μ) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const (w₀ μ)).congr_deriv (by ring)
    exact ((hc'μ.sub_const (v₀ μ)).sub h1).congr_deriv (by ring)
  have hddΔ0 : deriv (deriv Δ) 0 = 0 :=
    (hd2_rhs.congr_of_eventuallyEq hev_deriv).deriv
  exact ⟨hΔ_sm, hΔ0, hdΔ0, hddΔ0⟩

lemma contDiffOn_vec4_of_coords_qh
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Vec4} {U : Set X} {n : ℕ∞ω}
    (h : ∀ μ : Fin 4, ContDiffOn ℝ n (fun p => F p μ) U) :
    ContDiffOn ℝ n F U := by
  let e : (Fin 4 → ℝ) ≃L[ℝ] Vec4 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  have hfn : F = fun p => e (fun μ => F p μ) := by
    funext p; ext μ; rfl
  rw [hfn]
  exact e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr h)

/-- Coordinate derivative of `u ↦ covDerivCurveVec4 g (c u) (X u) (Y u) (Z u)` at `u = t₀`. -/
def covDerivCurveDerivVec4 (g : Sym2Field4) (z c' X₀ X' Y₀ Y' Z' : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    Z' σ +
      ∑ α : Fin 4, ∑ ν : Fin 4,
        ((∑ β : Fin 4, c' β * pderiv4 β (fun y => christoffel4 g y σ α ν) z) * X₀ α * Y₀ ν +
          christoffel4 g z σ α ν * X' α * Y₀ ν +
          christoffel4 g z σ α ν * X₀ α * Y' ν)

lemma covDeriv_commutator_riemann_coord4
    (g : Sym2Field4) (z L v w dv dw : Vec4)
    (hchr_symm : ∀ σ α ν : Fin 4, christoffel4 g z σ α ν = christoffel4 g z σ ν α)
    (hpderiv_chr_symm : ∀ β σ α ν : Fin 4,
      pderiv4 β (fun y => christoffel4 g y σ α ν) z =
        pderiv4 β (fun y => christoffel4 g y σ ν α) z)
    (σ : Fin 4) :
    covDerivCurveVec4 g z v (covDerivCurveVec4 g z v L dv)
      (covDerivCurveDerivVec4 g z v v w L dv dw) σ -
    covDerivCurveVec4 g z L (covDerivCurveVec4 g z v v w)
      (covDerivCurveDerivVec4 g z L v dv v dv dw) σ =
    ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      riemann4 g z σ ρ μ ν * v ρ * v μ * L ν := by
  dsimp [covDerivCurveVec4, covDerivCurveDerivVec4]
  unfold riemann4 TruthMines.Core.Geometry.Lorentzian.Coordinate.riemann
  have hc_WL :
      (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * w α * L ν) =
      (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * L α * w ν) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hchr_symm σ ν α]; ring
  have hc_VV' :
      (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * dv α * v ν) =
      (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * v α * dv ν) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hchr_symm σ ν α]; ring
  have hsplit1 :
      (∑ α : Fin 4, ∑ ν : Fin 4,
        ((∑ β : Fin 4, v β * pderiv4 β (fun y => christoffel4 g y σ α ν) z) * v α * L ν +
          christoffel4 g z σ α ν * w α * L ν +
          christoffel4 g z σ α ν * v α * dv ν)) =
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun y => christoffel4 g y σ ν ρ) z * v ρ * v μ * L ν) +
      (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * w α * L ν) +
      (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * v α * dv ν) := by
    have hmain :
        (∑ ρ : Fin 4, ∑ ν : Fin 4,
          (∑ μ : Fin 4, v μ * pderiv4 μ (fun y => christoffel4 g y σ ρ ν) z) * v ρ * L ν) =
        ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv4 μ (fun y => christoffel4 g y σ ν ρ) z * v ρ * v μ * L ν := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      calc (∑ ν : Fin 4,
              (∑ μ : Fin 4, v μ * pderiv4 μ (fun y => christoffel4 g y σ ρ ν) z) * v ρ * L ν)
          = ∑ ν : Fin 4, ∑ μ : Fin 4,
              pderiv4 μ (fun y => christoffel4 g y σ ν ρ) z * v ρ * v μ * L ν := by
              refine Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => by
                rw [hpderiv_chr_symm μ σ ρ ν]; ring
        _ = _ := Finset.sum_comm
    calc (∑ α : Fin 4, ∑ ν : Fin 4,
            ((∑ β : Fin 4, v β * pderiv4 β (fun y => christoffel4 g y σ α ν) z) * v α * L ν +
              christoffel4 g z σ α ν * w α * L ν +
              christoffel4 g z σ α ν * v α * dv ν))
        = (∑ α : Fin 4, ∑ ν : Fin 4,
            (∑ β : Fin 4, v β * pderiv4 β (fun y => christoffel4 g y σ α ν) z) * v α * L ν) +
          (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * w α * L ν) +
          (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * v α * dv ν) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = _ := by rw [hmain]
  have hsplit2 :
      (∑ α : Fin 4, ∑ ν : Fin 4,
        christoffel4 g z σ α ν * v α *
          (dv ν + ∑ β : Fin 4, ∑ τ : Fin 4, christoffel4 g z ν β τ * v β * L τ)) =
      (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * v α * dv ν) +
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ lam : Fin 4, christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ) *
          v ρ * v μ * L ν) := by
    have h1 :
        (∑ α : Fin 4, ∑ ν : Fin 4,
          christoffel4 g z σ α ν * v α *
            (dv ν + ∑ β : Fin 4, ∑ τ : Fin 4, christoffel4 g z ν β τ * v β * L τ)) =
        (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * v α * dv ν) +
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          christoffel4 g z σ μ lam * v μ *
            (∑ ρ : Fin 4, ∑ ν : Fin 4, christoffel4 g z lam ρ ν * v ρ * L ν)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [h1]
    congr 1
    calc (∑ μ : Fin 4, ∑ lam : Fin 4,
            christoffel4 g z σ μ lam * v μ *
              (∑ ρ : Fin 4, ∑ ν : Fin 4, christoffel4 g z lam ρ ν * v ρ * L ν))
        = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
            (∑ lam : Fin 4, christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ) *
              v ρ * v μ * L ν := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            calc (∑ lam : Fin 4,
                    christoffel4 g z σ μ lam * v μ *
                      (∑ ρ : Fin 4, ∑ ν : Fin 4, christoffel4 g z lam ρ ν * v ρ * L ν))
                = ∑ lam : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4,
                    christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ *
                      v ρ * v μ * L ν := by
                    refine Finset.sum_congr rfl fun lam _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ρ _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ν _ => by
                      rw [hchr_symm lam ρ ν]; ring
              _ = ∑ ρ : Fin 4, ∑ lam : Fin 4, ∑ ν : Fin 4,
                    christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ *
                      v ρ * v μ * L ν := Finset.sum_comm
              _ = ∑ ρ : Fin 4, ∑ ν : Fin 4,
                    (∑ lam : Fin 4, christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ) *
                      v ρ * v μ * L ν := by
                    refine Finset.sum_congr rfl fun ρ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun ν _ => by
                      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ = _ := Finset.sum_comm
  have hsplit3 :
      (∑ α : Fin 4, ∑ ν : Fin 4,
        ((∑ β : Fin 4, L β * pderiv4 β (fun y => christoffel4 g y σ α ν) z) * v α * v ν +
          christoffel4 g z σ α ν * dv α * v ν +
          christoffel4 g z σ α ν * v α * dv ν)) =
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        pderiv4 ν (fun y => christoffel4 g y σ μ ρ) z * v ρ * v μ * L ν) +
      2 * (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * v α * dv ν) := by
    have hmain :
        (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (∑ ν : Fin 4, L ν * pderiv4 ν (fun y => christoffel4 g y σ μ ρ) z) * v μ * v ρ) =
        ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv4 ν (fun y => christoffel4 g y σ μ ρ) z * v ρ * v μ * L ν := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => by ring
    calc (∑ α : Fin 4, ∑ ν : Fin 4,
            ((∑ β : Fin 4, L β * pderiv4 β (fun y => christoffel4 g y σ α ν) z) * v α * v ν +
              christoffel4 g z σ α ν * dv α * v ν +
              christoffel4 g z σ α ν * v α * dv ν))
        = (∑ α : Fin 4, ∑ ν : Fin 4,
            (∑ β : Fin 4, L β * pderiv4 β (fun y => christoffel4 g y σ α ν) z) * v α * v ν) +
          (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * dv α * v ν) +
          (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * v α * dv ν) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = _ := by rw [hmain, hc_VV']; ring
  have hsplit4 :
      (∑ α : Fin 4, ∑ lam : Fin 4,
        christoffel4 g z σ α lam * L α *
          (w lam + ∑ μ : Fin 4, ∑ ρ : Fin 4, christoffel4 g z lam μ ρ * v μ * v ρ)) =
      (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * L α * w ν) +
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ lam : Fin 4, christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ) *
          v ρ * v μ * L ν) := by
    have h1 :
        (∑ α : Fin 4, ∑ lam : Fin 4,
          christoffel4 g z σ α lam * L α *
            (w lam + ∑ μ : Fin 4, ∑ ρ : Fin 4, christoffel4 g z lam μ ρ * v μ * v ρ)) =
        (∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g z σ α ν * L α * w ν) +
        (∑ ν : Fin 4, ∑ lam : Fin 4,
          christoffel4 g z σ ν lam * L ν *
            (∑ μ : Fin 4, ∑ ρ : Fin 4, christoffel4 g z lam μ ρ * v μ * v ρ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => by ring
    rw [h1]
    congr 1
    calc (∑ ν : Fin 4, ∑ lam : Fin 4,
            christoffel4 g z σ ν lam * L ν *
              (∑ μ : Fin 4, ∑ ρ : Fin 4, christoffel4 g z lam μ ρ * v μ * v ρ))
        = ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
            (∑ lam : Fin 4, christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ) *
              v ρ * v μ * L ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            calc (∑ lam : Fin 4,
                    christoffel4 g z σ ν lam * L ν *
                      (∑ μ : Fin 4, ∑ ρ : Fin 4, christoffel4 g z lam μ ρ * v μ * v ρ))
                = ∑ lam : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
                    christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ *
                      v ρ * v μ * L ν := by
                    refine Finset.sum_congr rfl fun lam _ => ?_
                    rw [Finset.mul_sum, Finset.sum_comm]
                    refine Finset.sum_congr rfl fun ρ _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun μ _ => by ring
              _ = ∑ ρ : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4,
                    christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ *
                      v ρ * v μ * L ν := Finset.sum_comm
              _ = ∑ ρ : Fin 4, ∑ μ : Fin 4,
                    (∑ lam : Fin 4, christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ) *
                      v ρ * v μ * L ν := by
                    refine Finset.sum_congr rfl fun ρ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun μ _ => by
                      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
  rw [hsplit1, hsplit2, hsplit3, hsplit4, hc_WL]
  have hriem_combine :
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (pderiv4 μ (fun y => christoffel4 g y σ ν ρ) z -
          pderiv4 ν (fun y => christoffel4 g y σ μ ρ) z +
          ∑ lam : Fin 4,
            (christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ -
              christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ)) *
          v ρ * v μ * L ν) =
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        pderiv4 μ (fun y => christoffel4 g y σ ν ρ) z * v ρ * v μ * L ν) -
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        pderiv4 ν (fun y => christoffel4 g y σ μ ρ) z * v ρ * v μ * L ν) +
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ lam : Fin 4, christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ) *
          v ρ * v μ * L ν) -
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ lam : Fin 4, christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ) *
          v ρ * v μ * L ν) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => by
      rw [Finset.sum_sub_distrib]; ring
  rw [hriem_combine]
  ring

lemma vec4_add_coord_qh (x y : Vec4) (μ : Fin 4) : (x + y) μ = x μ + y μ := rfl
lemma vec4_sub_coord_qh (x y : Vec4) (μ : Fin 4) : (x - y) μ = x μ - y μ := rfl
lemma vec4_smul_coord_qh (c : ℝ) (x : Vec4) (μ : Fin 4) : (c • x) μ = c * x μ := rfl
lemma vec4_zero_coord_qh (μ : Fin 4) : (0 : Vec4) μ = 0 := rfl

lemma contDiffAt_differentiableAt_qh
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x : X} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

lemma contDiffOn_differentiableAt_qh
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : X} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  contDiffAt_differentiableAt_qh (hf.contDiffAt (hU.mem_nhds hx))

/-- Energy `g(Γ(u, s))(∂_s Γ(u, s), ∂_s Γ(u, s))` of the two-parameter variation `twoParamVar4`. -/
def twoParamEnergy4 (g : Sym2Field4) (γ V W c₀ c₁ : ℝ → Vec4) (u s : ℝ) : ℝ :=
  quadForm4 (g (twoParamVar4 γ V W c₀ c₁ u s)) (twoParamVel4 γ V W c₀ c₁ u s)

/-- Joint `C^∞` smoothness of `twoParamVar4`, `twoParamVel4`, and `twoParamEnergy4`. -/
lemma contDiffOn_twoParamVar4_and_energy
    {E : Set Vec4}
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    {δ₀ : ℝ}
    {γ V W c₀ c₁ : ℝ → Vec4}
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ₀) (1 + δ₀)))
    (hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V (Ioo (-δ₀) (1 + δ₀)))
    (hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W (Ioo (-δ₀) (1 + δ₀)))
    (hc₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₀ (Ioo (-δ₀) δ₀))
    (hc₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₁ (Ioo (-δ₀) δ₀)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => twoParamVar4 γ V W c₀ c₁ p.1 p.2)
      (Ioo (-δ₀) δ₀ ×ˢ Ioo (-δ₀) (1 + δ₀)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => twoParamVel4 γ V W c₀ c₁ p.1 p.2)
      (Ioo (-δ₀) δ₀ ×ˢ Ioo (-δ₀) (1 + δ₀)) ∧
    (∀ {δ₁ : ℝ}, 0 < δ₁ → δ₁ ≤ δ₀ →
      (∀ p ∈ Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₁) (1 + δ₁),
        twoParamVar4 γ V W c₀ c₁ p.1 p.2 ∈ E) →
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => twoParamEnergy4 g γ V W c₀ c₁ p.1 p.2)
        (Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₁) (1 + δ₁))) := by
  have hγ'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Ioo (-δ₀) (1 + δ₀)) :=
    contDiffOn_deriv_vec4_qh isOpen_Ioo hγ_sm
  have hV'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv V) (Ioo (-δ₀) (1 + δ₀)) :=
    contDiffOn_deriv_vec4_qh isOpen_Ioo hV_sm
  have hW'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv W) (Ioo (-δ₀) (1 + δ₀)) :=
    contDiffOn_deriv_vec4_qh isOpen_Ioo hW_sm
  let U₂ : Set (ℝ × ℝ) := Ioo (-δ₀) δ₀ ×ˢ Ioo (-δ₀) (1 + δ₀)
  have hΔ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => c₀ u - γ 0 - u • V 0 - (u ^ 2 / 2) • W 0) (Ioo (-δ₀) δ₀) := by
    refine contDiffOn_vec4_of_coords_qh fun μ => ?_
    have hfn : (fun u => (c₀ u - γ 0 - u • V 0 - (u ^ 2 / 2) • W 0) μ) =
        fun u => c₀ u μ - γ 0 μ - u * V 0 μ - (u ^ 2 / 2) * W 0 μ := by
      funext u; simp only [vec4_sub_coord_qh, vec4_smul_coord_qh]
    rw [hfn]
    have hcμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => c₀ u μ) (Ioo (-δ₀) δ₀) :=
      (vec4CoordCLM μ).contDiff.comp_contDiffOn hc₀_sm
    have hid_u : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => u) (Ioo (-δ₀) δ₀) := contDiffOn_id
    have hu1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => u * V 0 μ) (Ioo (-δ₀) δ₀) :=
      hid_u.mul (contDiffOn_const (c := V 0 μ))
    have hu2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => (u ^ 2 / 2) * W 0 μ) (Ioo (-δ₀) δ₀) :=
      ((hid_u.pow 2).div_const (2 : ℝ)).mul (contDiffOn_const (c := W 0 μ))
    exact ((hcμ.sub (contDiffOn_const (c := γ 0 μ))).sub hu1).sub hu2
  have hΔ₁_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => c₁ u - γ 1 - u • V 1 - (u ^ 2 / 2) • W 1) (Ioo (-δ₀) δ₀) := by
    refine contDiffOn_vec4_of_coords_qh fun μ => ?_
    have hfn : (fun u => (c₁ u - γ 1 - u • V 1 - (u ^ 2 / 2) • W 1) μ) =
        fun u => c₁ u μ - γ 1 μ - u * V 1 μ - (u ^ 2 / 2) * W 1 μ := by
      funext u; simp only [vec4_sub_coord_qh, vec4_smul_coord_qh]
    rw [hfn]
    have hcμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => c₁ u μ) (Ioo (-δ₀) δ₀) :=
      (vec4CoordCLM μ).contDiff.comp_contDiffOn hc₁_sm
    have hid_u : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => u) (Ioo (-δ₀) δ₀) := contDiffOn_id
    have hu1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => u * V 1 μ) (Ioo (-δ₀) δ₀) :=
      hid_u.mul (contDiffOn_const (c := V 1 μ))
    have hu2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => (u ^ 2 / 2) * W 1 μ) (Ioo (-δ₀) δ₀) :=
      ((hid_u.pow 2).div_const (2 : ℝ)).mul (contDiffOn_const (c := W 1 μ))
    exact ((hcμ.sub (contDiffOn_const (c := γ 1 μ))).sub hu1).sub hu2
  have hΓ_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => twoParamVar4 γ V W c₀ c₁ p.1 p.2) U₂ := by
    refine contDiffOn_vec4_of_coords_qh fun μ => ?_
    have hfn : (fun p : ℝ × ℝ => twoParamVar4 γ V W c₀ c₁ p.1 p.2 μ) =
        fun p : ℝ × ℝ =>
          γ p.2 μ + p.1 * V p.2 μ + (p.1 ^ 2 / 2) * W p.2 μ +
            (1 - p.2) * (c₀ p.1 - γ 0 - p.1 • V 0 - (p.1 ^ 2 / 2) • W 0) μ +
            p.2 * (c₁ p.1 - γ 1 - p.1 • V 1 - (p.1 ^ 2 / 2) • W 1) μ := by
      funext p; unfold twoParamVar4
      simp only [vec4_add_coord_qh, vec4_smul_coord_qh]
    rw [hfn]
    have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) U₂ := contDiff_fst.contDiffOn
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) U₂ := contDiff_snd.contDiffOn
    have hu2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 / 2) U₂ :=
      (hu.pow 2).div_const (2 : ℝ)
    have h1s : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 1 - p.2) U₂ :=
      (contDiffOn_const (c := (1 : ℝ))).sub hs
    have hcγ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => γ p.2 μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hγ_sm).comp hs (fun p hp => hp.2)
    have hcV : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => V p.2 μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hV_sm).comp hs (fun p hp => hp.2)
    have hcW : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => W p.2 μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hW_sm).comp hs (fun p hp => hp.2)
    have hcΔ₀ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => (c₀ p.1 - γ 0 - p.1 • V 0 - (p.1 ^ 2 / 2) • W 0) μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hΔ₀_cd).comp hu (fun p hp => hp.1)
    have hcΔ₁ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => (c₁ p.1 - γ 1 - p.1 • V 1 - (p.1 ^ 2 / 2) • W 1) μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hΔ₁_cd).comp hu (fun p hp => hp.1)
    exact (((hcγ.add (hu.mul hcV)).add (hu2.mul hcW)).add (h1s.mul hcΔ₀)).add (hs.mul hcΔ₁)
  have hT_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => twoParamVel4 γ V W c₀ c₁ p.1 p.2) U₂ := by
    refine contDiffOn_vec4_of_coords_qh fun μ => ?_
    have hfn : (fun p : ℝ × ℝ => twoParamVel4 γ V W c₀ c₁ p.1 p.2 μ) =
        fun p : ℝ × ℝ =>
          deriv γ p.2 μ + p.1 * deriv V p.2 μ + (p.1 ^ 2 / 2) * deriv W p.2 μ -
            (c₀ p.1 - γ 0 - p.1 • V 0 - (p.1 ^ 2 / 2) • W 0) μ +
            (c₁ p.1 - γ 1 - p.1 • V 1 - (p.1 ^ 2 / 2) • W 1) μ := by
      funext p; unfold twoParamVel4
      simp only [vec4_add_coord_qh, vec4_sub_coord_qh, vec4_smul_coord_qh]
    rw [hfn]
    have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) U₂ := contDiff_fst.contDiffOn
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) U₂ := contDiff_snd.contDiffOn
    have hu2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 / 2) U₂ :=
      (hu.pow 2).div_const (2 : ℝ)
    have hcγ' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv γ p.2 μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hγ'_sm).comp hs (fun p hp => hp.2)
    have hcV' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv V p.2 μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hV'_sm).comp hs (fun p hp => hp.2)
    have hcW' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv W p.2 μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hW'_sm).comp hs (fun p hp => hp.2)
    have hcΔ₀ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => (c₀ p.1 - γ 0 - p.1 • V 0 - (p.1 ^ 2 / 2) • W 0) μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hΔ₀_cd).comp hu (fun p hp => hp.1)
    have hcΔ₁ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => (c₁ p.1 - γ 1 - p.1 • V 1 - (p.1 ^ 2 / 2) • W 1) μ) U₂ :=
      ((vec4CoordCLM μ).contDiff.comp_contDiffOn hΔ₁_cd).comp hu (fun p hp => hp.1)
    exact (((hcγ'.add (hu.mul hcV')).add (hu2.mul hcW')).sub hcΔ₀).add hcΔ₁
  refine ⟨hΓ_cd, hT_cd, ?_⟩
  intro δ₁ _ hle hmaps
  let V₂ := Ioo (-δ₁) δ₁ ×ˢ Ioo (-δ₁) (1 + δ₁)
  have hsub : V₂ ⊆ U₂ :=
    prod_mono (Ioo_subset_Ioo (by linarith) hle)
      (Ioo_subset_Ioo (by linarith) (by linarith))
  unfold twoParamEnergy4 quadForm4 bilinForm4
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  have hg_comp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => g (twoParamVar4 γ V W c₀ c₁ p.1 p.2) μ ν) V₂ :=
    (hg_sm μ ν).comp (hΓ_cd.mono hsub) hmaps
  have hTμ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => twoParamVel4 γ V W c₀ c₁ p.1 p.2 μ) V₂ :=
    (vec4CoordCLM μ).contDiff.comp_contDiffOn (hT_cd.mono hsub)
  have hTν : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => twoParamVel4 γ V W c₀ c₁ p.1 p.2 ν) V₂ :=
    (vec4CoordCLM ν).contDiff.comp_contDiffOn (hT_cd.mono hsub)
  exact (hg_comp.mul hTμ).mul hTν

lemma twoParamVar4_slice_derivs_at_zero4
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {γ V W c₀ c₁ : ℝ → Vec4}
    (hc₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₀ (Ioo (-δ₀) δ₀))
    (hc₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₁ (Ioo (-δ₀) δ₀))
    (hc₀_0 : c₀ 0 = γ 0) (hdc₀_0 : deriv c₀ 0 = V 0)
    (hddc₀_0 : deriv (deriv c₀) 0 = W 0)
    (hc₁_0 : c₁ 0 = γ 1) (hdc₁_0 : deriv c₁ 0 = V 1)
    (hddc₁_0 : deriv (deriv c₁) 0 = W 1)
    (s : ℝ) :
    deriv (fun u => twoParamVar4 γ V W c₀ c₁ u s) 0 = V s ∧
    deriv (deriv (fun u => twoParamVar4 γ V W c₀ c₁ u s)) 0 = W s ∧
    deriv (fun u => twoParamVel4 γ V W c₀ c₁ u s) 0 = deriv V s ∧
    deriv (deriv (fun u => twoParamVel4 γ V W c₀ c₁ u s)) 0 = deriv W s := by
  have h0_in_u : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨by linarith, by linarith⟩
  obtain ⟨hΔ₀_at, _, hdΔ₀_0, hddΔ₀_0⟩ :=
    taylor2_rem_derivs_zero4 (hc₀_sm.contDiffAt (isOpen_Ioo.mem_nhds h0_in_u))
      hc₀_0 hdc₀_0 hddc₀_0
  obtain ⟨hΔ₁_at, _, hdΔ₁_0, hddΔ₁_0⟩ :=
    taylor2_rem_derivs_zero4 (hc₁_sm.contDiffAt (isOpen_Ioo.mem_nhds h0_in_u))
      hc₁_0 hdc₁_0 hddc₁_0
  have hΔ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => c₀ u - γ 0 - u • V 0 - (u ^ 2 / 2) • W 0) (Ioo (-δ₀) δ₀) := by
    refine contDiffOn_vec4_of_coords_qh fun μ => ?_
    have hfn : (fun u => (c₀ u - γ 0 - u • V 0 - (u ^ 2 / 2) • W 0) μ) =
        fun u => c₀ u μ - γ 0 μ - u * V 0 μ - (u ^ 2 / 2) * W 0 μ := by
      funext u; simp only [vec4_sub_coord_qh, vec4_smul_coord_qh]
    rw [hfn]
    have hcμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => c₀ u μ) (Ioo (-δ₀) δ₀) :=
      (vec4CoordCLM μ).contDiff.comp_contDiffOn hc₀_sm
    have hid_u : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => u) (Ioo (-δ₀) δ₀) := contDiffOn_id
    exact ((hcμ.sub (contDiffOn_const (c := γ 0 μ))).sub
      (hid_u.mul (contDiffOn_const (c := V 0 μ)))).sub
      (((hid_u.pow 2).div_const (2 : ℝ)).mul (contDiffOn_const (c := W 0 μ)))
  have hΔ₁_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => c₁ u - γ 1 - u • V 1 - (u ^ 2 / 2) • W 1) (Ioo (-δ₀) δ₀) := by
    refine contDiffOn_vec4_of_coords_qh fun μ => ?_
    have hfn : (fun u => (c₁ u - γ 1 - u • V 1 - (u ^ 2 / 2) • W 1) μ) =
        fun u => c₁ u μ - γ 1 μ - u * V 1 μ - (u ^ 2 / 2) * W 1 μ := by
      funext u; simp only [vec4_sub_coord_qh, vec4_smul_coord_qh]
    rw [hfn]
    have hcμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => c₁ u μ) (Ioo (-δ₀) δ₀) :=
      (vec4CoordCLM μ).contDiff.comp_contDiffOn hc₁_sm
    have hid_u : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ => u) (Ioo (-δ₀) δ₀) := contDiffOn_id
    exact ((hcμ.sub (contDiffOn_const (c := γ 1 μ))).sub
      (hid_u.mul (contDiffOn_const (c := V 1 μ)))).sub
      (((hid_u.pow 2).div_const (2 : ℝ)).mul (contDiffOn_const (c := W 1 μ)))
  have hd0' : HasDerivAt (deriv (fun u => c₀ u - γ 0 - u • V 0 - (u ^ 2 / 2) • W 0)) 0 0 := by
    rw [← hddΔ₀_0]
    exact (contDiffAt_differentiableAt_qh (contDiffAt_deriv_vec4_qh hΔ₀_at)).hasDerivAt
  have hd1' : HasDerivAt (deriv (fun u => c₁ u - γ 1 - u • V 1 - (u ^ 2 / 2) • W 1)) 0 0 := by
    rw [← hddΔ₁_0]
    exact (contDiffAt_differentiableAt_qh (contDiffAt_deriv_vec4_qh hΔ₁_at)).hasDerivAt
  have hα_hd_on : ∀ u ∈ Ioo (-δ₀) δ₀,
      HasDerivAt (fun τ => twoParamVar4 γ V W c₀ c₁ τ s)
        (V s + u • W s +
          (1 - s) • deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
          s • deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u) u := by
    intro u hu
    rw [vec4_hasDerivAt_iff_coords]
    intro μ
    have hd0μ := (vec4_hasDerivAt_iff_coords.mp
      (contDiffOn_differentiableAt_qh isOpen_Ioo hΔ₀_cd hu).hasDerivAt) μ
    have hd1μ := (vec4_hasDerivAt_iff_coords.mp
      (contDiffOn_differentiableAt_qh isOpen_Ioo hΔ₁_cd hu).hasDerivAt) μ
    have h1 : HasDerivAt (fun τ : ℝ => τ * V s μ) (V s μ) u :=
      ((hasDerivAt_id' u).mul_const (V s μ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ : ℝ => (τ ^ 2 / 2) * W s μ) (u * W s μ) u := by
      have hp : HasDerivAt (fun τ : ℝ => τ * τ) (u + u) u :=
        ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).congr_deriv (by ring)
      have hfn : (fun τ : ℝ => (τ ^ 2 / 2) * W s μ) =
          fun τ : ℝ => ((τ * τ) / 2) * W s μ := funext fun τ => by ring
      rw [hfn]
      exact ((hp.div_const (2 : ℝ)).mul_const (W s μ)).congr_deriv (by ring)
    have hfn_α : (fun τ : ℝ => twoParamVar4 γ V W c₀ c₁ τ s μ) =
        fun τ : ℝ => γ s μ + τ * V s μ + (τ ^ 2 / 2) * W s μ +
          (1 - s) * (c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) μ +
          s * (c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) μ := by
      funext τ; unfold twoParamVar4; simp only [vec4_add_coord_qh, vec4_smul_coord_qh]
    have hval_α :
        (V s + u • W s +
          (1 - s) • deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
          s • deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u) μ =
        V s μ + u * W s μ +
          (1 - s) * deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u μ +
          s * deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u μ := by
      simp only [vec4_add_coord_qh, vec4_smul_coord_qh]
    rw [hfn_α, hval_α]
    exact (((((hasDerivAt_const u (γ s μ)).add h1).add h2).add
      (hd0μ.const_mul (1 - s))).add (hd1μ.const_mul s)).congr_deriv (by ring)
  have hdα_0 : deriv (fun u => twoParamVar4 γ V W c₀ c₁ u s) 0 = V s := by
    rw [(hα_hd_on 0 h0_in_u).deriv, hdΔ₀_0, hdΔ₁_0]
    ext μ; simp only [vec4_add_coord_qh, vec4_smul_coord_qh, vec4_zero_coord_qh]; ring
  have hddα_0 : deriv (deriv (fun u => twoParamVar4 γ V W c₀ c₁ u s)) 0 = W s := by
    have hev : deriv (fun u => twoParamVar4 γ V W c₀ c₁ u s) =ᶠ[𝓝 (0 : ℝ)]
        fun u => V s + u • W s +
          (1 - s) • deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
          s • deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_in_u] with u hu
      exact (hα_hd_on u hu).deriv
    have hrhs : HasDerivAt
        (fun u => V s + u • W s +
          (1 - s) • deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
          s • deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u) (W s) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      intro μ
      have hd0'μ : HasDerivAt
          (fun u => deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u μ) 0 0 :=
        (vec4_hasDerivAt_iff_coords.mp hd0') μ
      have hd1'μ : HasDerivAt
          (fun u => deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u μ) 0 0 :=
        (vec4_hasDerivAt_iff_coords.mp hd1') μ
      have h1 : HasDerivAt (fun u : ℝ => u * W s μ) (W s μ) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).mul_const (W s μ)).congr_deriv (by ring)
      have hfn_r :
          (fun u => (V s + u • W s +
            (1 - s) • deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
            s • deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u) μ) =
          fun u : ℝ => V s μ + u * W s μ +
            (1 - s) * deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u μ +
            s * deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u μ := by
        funext u; simp only [vec4_add_coord_qh, vec4_smul_coord_qh]
      rw [hfn_r]
      exact ((((hasDerivAt_const (0 : ℝ) (V s μ)).add h1).add
        (hd0'μ.const_mul (1 - s))).add (hd1'μ.const_mul s)).congr_deriv (by ring)
    exact (hrhs.congr_of_eventuallyEq hev).deriv
  have hT_hd_on : ∀ u ∈ Ioo (-δ₀) δ₀,
      HasDerivAt (fun τ => twoParamVel4 γ V W c₀ c₁ τ s)
        (deriv V s + u • deriv W s -
          deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
          deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u) u := by
    intro u hu
    rw [vec4_hasDerivAt_iff_coords]
    intro μ
    have hd0μ := (vec4_hasDerivAt_iff_coords.mp
      (contDiffOn_differentiableAt_qh isOpen_Ioo hΔ₀_cd hu).hasDerivAt) μ
    have hd1μ := (vec4_hasDerivAt_iff_coords.mp
      (contDiffOn_differentiableAt_qh isOpen_Ioo hΔ₁_cd hu).hasDerivAt) μ
    have h1 : HasDerivAt (fun τ : ℝ => τ * deriv V s μ) (deriv V s μ) u :=
      ((hasDerivAt_id' u).mul_const (deriv V s μ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ : ℝ => (τ ^ 2 / 2) * deriv W s μ) (u * deriv W s μ) u := by
      have hp : HasDerivAt (fun τ : ℝ => τ * τ) (u + u) u :=
        ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).congr_deriv (by ring)
      have hfn : (fun τ : ℝ => (τ ^ 2 / 2) * deriv W s μ) =
          fun τ : ℝ => ((τ * τ) / 2) * deriv W s μ := funext fun τ => by ring
      rw [hfn]
      exact ((hp.div_const (2 : ℝ)).mul_const (deriv W s μ)).congr_deriv (by ring)
    have hfn_T : (fun τ : ℝ => twoParamVel4 γ V W c₀ c₁ τ s μ) =
        fun τ : ℝ => deriv γ s μ + τ * deriv V s μ + (τ ^ 2 / 2) * deriv W s μ -
          (c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) μ +
          (c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) μ := by
      funext τ; unfold twoParamVel4
      simp only [vec4_add_coord_qh, vec4_sub_coord_qh, vec4_smul_coord_qh]
    have hval_T :
        (deriv V s + u • deriv W s -
          deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
          deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u) μ =
        deriv V s μ + u * deriv W s μ -
          deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u μ +
          deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u μ := by
      simp only [vec4_add_coord_qh, vec4_sub_coord_qh, vec4_smul_coord_qh]
    rw [hfn_T, hval_T]
    exact (((((hasDerivAt_const u (deriv γ s μ)).add h1).add h2).sub hd0μ).add hd1μ).congr_deriv
      (by ring)
  have hdT_0 : deriv (fun u => twoParamVel4 γ V W c₀ c₁ u s) 0 = deriv V s := by
    rw [(hT_hd_on 0 h0_in_u).deriv, hdΔ₀_0, hdΔ₁_0]
    ext μ; simp only [vec4_add_coord_qh, vec4_sub_coord_qh, vec4_smul_coord_qh, vec4_zero_coord_qh]; ring
  have hddT_0 : deriv (deriv (fun u => twoParamVel4 γ V W c₀ c₁ u s)) 0 = deriv W s := by
    have hev : deriv (fun u => twoParamVel4 γ V W c₀ c₁ u s) =ᶠ[𝓝 (0 : ℝ)]
        fun u => deriv V s + u • deriv W s -
          deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
          deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_in_u] with u hu
      exact (hT_hd_on u hu).deriv
    have hrhs : HasDerivAt
        (fun u => deriv V s + u • deriv W s -
          deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
          deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u) (deriv W s) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      intro μ
      have hd0'μ : HasDerivAt
          (fun u => deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u μ) 0 0 :=
        (vec4_hasDerivAt_iff_coords.mp hd0') μ
      have hd1'μ : HasDerivAt
          (fun u => deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u μ) 0 0 :=
        (vec4_hasDerivAt_iff_coords.mp hd1') μ
      have h1 : HasDerivAt (fun u : ℝ => u * deriv W s μ) (deriv W s μ) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).mul_const (deriv W s μ)).congr_deriv (by ring)
      have hfn_r :
          (fun u => (deriv V s + u • deriv W s -
            deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u +
            deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u) μ) =
          fun u : ℝ => deriv V s μ + u * deriv W s μ -
            deriv (fun τ => c₀ τ - γ 0 - τ • V 0 - (τ ^ 2 / 2) • W 0) u μ +
            deriv (fun τ => c₁ τ - γ 1 - τ • V 1 - (τ ^ 2 / 2) • W 1) u μ := by
        funext u; simp only [vec4_add_coord_qh, vec4_sub_coord_qh, vec4_smul_coord_qh]
      rw [hfn_r]
      exact ((((hasDerivAt_const (0 : ℝ) (deriv V s μ)).add h1).sub hd0'μ).add hd1'μ).congr_deriv
        (by ring)
    exact (hrhs.congr_of_eventuallyEq hev).deriv
  exact ⟨hdα_0, hddα_0, hdT_0, hddT_0⟩

lemma hasDerivAt_covDerivCurveVec4_qh
    {g : Sym2Field4} {c X Y Z : ℝ → Vec4} {c' X' Y' Z' : Vec4} {t₀ : ℝ}
    (hchr_d : ∀ σ α ν : Fin 4, DifferentiableAt ℝ (fun y => christoffel4 g y σ α ν) (c t₀))
    (hc : HasDerivAt c c' t₀)
    (hX : HasDerivAt X X' t₀)
    (hY : HasDerivAt Y Y' t₀)
    (hZ : HasDerivAt Z Z' t₀) :
    HasDerivAt (fun u => covDerivCurveVec4 g (c u) (X u) (Y u) (Z u))
      (covDerivCurveDerivVec4 g (c t₀) c' (X t₀) X' (Y t₀) Y' Z') t₀ := by
  rw [vec4_hasDerivAt_iff_coords]
  intro σ
  have hfn : (fun u => covDerivCurveVec4 g (c u) (X u) (Y u) (Z u) σ) =
      fun u => Z u σ + ∑ α : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (c u) σ α ν * X u α * Y u ν := by
    funext u; rfl
  rw [hfn]
  change HasDerivAt _ (Z' σ + ∑ α : Fin 4, ∑ ν : Fin 4,
    ((∑ β : Fin 4, c' β * pderiv4 β (fun y => christoffel4 g y σ α ν) (c t₀)) *
      X t₀ α * Y t₀ ν +
      christoffel4 g (c t₀) σ α ν * X' α * Y t₀ ν +
      christoffel4 g (c t₀) σ α ν * X t₀ α * Y' ν)) t₀
  have h1 : HasDerivAt (fun u => Z u σ) (Z' σ) t₀ :=
    (vec4_hasDerivAt_iff_coords.mp hZ) σ
  have h2 : HasDerivAt
      (fun u => ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g (c u) σ α ν * X u α * Y u ν)
      (∑ α : Fin 4, ∑ ν : Fin 4,
        ((∑ β : Fin 4, c' β * pderiv4 β (fun y => christoffel4 g y σ α ν) (c t₀)) *
          X t₀ α * Y t₀ ν +
          christoffel4 g (c t₀) σ α ν * X' α * Y t₀ ν +
          christoffel4 g (c t₀) σ α ν * X t₀ α * Y' ν)) t₀ := by
    have hfn_sum :
        (fun u => ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g (c u) σ α ν * X u α * Y u ν) =
        ∑ α ∈ (Finset.univ : Finset (Fin 4)),
          ∑ ν ∈ (Finset.univ : Finset (Fin 4)),
            fun u => christoffel4 g (c u) σ α ν * X u α * Y u ν := by
      funext u; simp only [Finset.sum_apply]
    rw [hfn_sum]
    refine HasDerivAt.sum fun α _ => HasDerivAt.sum fun ν _ => ?_
    have hchr_u : HasDerivAt (fun u => christoffel4 g (c u) σ α ν)
        (∑ β : Fin 4, c' β * pderiv4 β (fun y => christoffel4 g y σ α ν) (c t₀)) t₀ := by
      have hcomp := (hchr_d σ α ν).hasFDerivAt.comp_hasDerivAt t₀ hc
      rwa [fderiv_apply_eq_sum_pderiv4_qh (hchr_d σ α ν) c'] at hcomp
    have hXα : HasDerivAt (fun u => X u α) (X' α) t₀ :=
      (vec4_hasDerivAt_iff_coords.mp hX) α
    have hYν : HasDerivAt (fun u => Y u ν) (Y' ν) t₀ :=
      (vec4_hasDerivAt_iff_coords.mp hY) ν
    exact ((hchr_u.fun_mul hXα).fun_mul hYν).congr_deriv (by ring)
  exact h1.add h2

/-- **Covariant First and Second Variation of Curve Energy Along an Affine Geodesic**:
for `Γ(u, s) = twoParamVar4 γ V W c₀ c₁ u s` and `E_var(u, s) = twoParamEnergy4 g γ V W c₀ c₁ u s`
around an affine geodesic `γ : (-δ₀, 1 + δ₀) → E`:
1. at `u = 0`, `(1/2) ∂_u E_var(0, s) = (d/ds)[bilinForm4 (g (γ s)) (V s) (deriv γ s)]`,
2. at `u = 0`, `(1/2) ∂_u² E_var(0, s) = (d/ds)[bilinForm4 (g (γ s)) (covAccelVec4 g (γ s) (V s) (W s)) (deriv γ s)] + quadForm4 (g (γ s)) (D_s V s) + ∑_{α,σ,ρ,μ,ν} g (γ s) α σ * riemann4 g (γ s) σ ρ μ ν * deriv γ s α * V s ρ * V s μ * deriv γ s ν`. -/
theorem two_param_energy_derivs_at_zero4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {γ V W c₀ c₁ : ℝ → Vec4}
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ₀) (1 + δ₀)))
    (hγ_maps : MapsTo γ (Ioo (-δ₀) (1 + δ₀)) E)
    (hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V (Ioo (-δ₀) (1 + δ₀)))
    (hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W (Ioo (-δ₀) (1 + δ₀)))
    (hc₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₀ (Ioo (-δ₀) δ₀))
    (hc₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₁ (Ioo (-δ₀) δ₀))
    (hc₀_0 : c₀ 0 = γ 0) (hdc₀_0 : deriv c₀ 0 = V 0)
    (hddc₀_0 : deriv (deriv c₀) 0 = W 0)
    (hc₁_0 : c₁ 0 = γ 1) (hdc₁_0 : deriv c₁ 0 = V 1)
    (hddc₁_0 : deriv (deriv c₁) 0 = W 1)
    (hγ_geod : ∀ s ∈ Ioo (-δ₀) (1 + δ₀),
      covAccelVec4 g (γ s) (deriv γ s) (deriv (deriv γ) s) = 0)
    {s : ℝ} (hs : s ∈ Ioo (-δ₀) (1 + δ₀)) :
    deriv (fun u => twoParamEnergy4 g γ V W c₀ c₁ u s) 0 =
      2 * deriv (fun τ => bilinForm4 (g (γ τ)) (V τ) (deriv γ τ)) s ∧
    deriv (deriv (fun u => twoParamEnergy4 g γ V W c₀ c₁ u s)) 0 =
      2 * (deriv (fun τ => bilinForm4 (g (γ τ))
            (covAccelVec4 g (γ τ) (V τ) (W τ)) (deriv γ τ)) s +
        quadForm4 (g (γ s)) (covDerivCurveVec4 g (γ s) (deriv γ s) (V s) (deriv V s)) +
        ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          g (γ s) α σ * riemann4 g (γ s) σ ρ μ ν *
            deriv γ s α * V s ρ * V s μ * deriv γ s ν) := by
  obtain ⟨hΓ_cd, hT_cd, _⟩ :=
    contDiffOn_twoParamVar4_and_energy hg_sm hγ_sm hV_sm hW_sm hc₀_sm hc₁_sm
  obtain ⟨hdα_0, hddα_0, hdT_0, hddT_0⟩ :=
    twoParamVar4_slice_derivs_at_zero4 hδ₀ hc₀_sm hc₁_sm
      hc₀_0 hdc₀_0 hddc₀_0 hc₁_0 hdc₁_0 hddc₁_0 s
  have hγ'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Ioo (-δ₀) (1 + δ₀)) :=
    contDiffOn_deriv_vec4_qh isOpen_Ioo hγ_sm
  have h0_in_u : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨by linarith, by linarith⟩
  have hdet_ne : ∀ x ∈ E, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_lor x hx).det_neg
  have hchr_sm : ∀ σ α ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g x σ α ν) E := by
    intro σ α ν
    exact contDiffOn_christoffel4 hE hg_sm hdet_ne σ α ν
  have hchr_symm_E : ∀ z ∈ E, ∀ σ α ν : Fin 4,
      christoffel4 g z σ α ν = christoffel4 g z σ ν α := by
    intro z hz σ α ν
    refine christoffel4_symm_qh ?_ σ α ν
    filter_upwards [hE.mem_nhds hz] with w hw
    exact (hg_lor w hw).isSymm
  have hgs_E : γ s ∈ E := hγ_maps hs
  have hlor_s := hg_lor (γ s) hgs_E
  have hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => twoParamVar4 γ V W c₀ c₁ u s) (Ioo (-δ₀) δ₀) :=
    (hΓ_cd.comp (contDiff_id.prodMk (contDiff_const (c := s))).contDiffOn
      (fun u hu => ⟨hu, hs⟩)).congr (fun _ _ => by simp [Function.comp])
  have hT_s_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => twoParamVel4 γ V W c₀ c₁ u s) (Ioo (-δ₀) δ₀) :=
    (hT_cd.comp (contDiff_id.prodMk (contDiff_const (c := s))).contDiffOn
      (fun u hu => ⟨hu, hs⟩)).congr (fun _ _ => by simp [Function.comp])
  have hα_0 : twoParamVar4 γ V W c₀ c₁ 0 s = γ s := twoParamVar4_at_u_zero hc₀_0 hc₁_0 s
  have hT_0 : twoParamVel4 γ V W c₀ c₁ 0 s = deriv γ s := twoParamVel4_at_u_zero hc₀_0 hc₁_0 s
  have hα_maps_nhds : ∀ᶠ u in 𝓝 (0 : ℝ),
      u ∈ Ioo (-δ₀) δ₀ ∧ twoParamVar4 γ V W c₀ c₁ u s ∈ E := by
    have hcont : ContinuousAt (fun u => twoParamVar4 γ V W c₀ c₁ u s) 0 :=
      (hα_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_in_u)).continuousAt
    have hmemE : twoParamVar4 γ V W c₀ c₁ 0 s ∈ E := by rw [hα_0]; exact hgs_E
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds h0_in_u)
      (hcont.preimage_mem_nhds (hE.mem_nhds hmemE))
  have hE_first_nhds : ∀ᶠ u in 𝓝 (0 : ℝ),
      HasDerivAt (fun w => twoParamEnergy4 g γ V W c₀ c₁ w s)
        (2 * bilinForm4 (g (twoParamVar4 γ V W c₀ c₁ u s))
          (covDerivCurveVec4 g (twoParamVar4 γ V W c₀ c₁ u s)
            (deriv (fun τ => twoParamVar4 γ V W c₀ c₁ τ s) u)
            (twoParamVel4 γ V W c₀ c₁ u s)
            (deriv (fun τ => twoParamVel4 γ V W c₀ c₁ τ s) u))
          (twoParamVel4 γ V W c₀ c₁ u s)) u := by
    filter_upwards [hα_maps_nhds] with u ⟨hu_I, hu_E⟩
    have hlor_u := hg_lor (twoParamVar4 γ V W c₀ c₁ u s) hu_E
    have hα_d := (contDiffOn_differentiableAt_qh isOpen_Ioo hα_cd hu_I).hasDerivAt
    have hT_d := (contDiffOn_differentiableAt_qh isOpen_Ioo hT_s_cd hu_I).hasDerivAt
    have hd := hasDerivAt_bilinForm4_covDerivCurveVec4
      (γ := fun w => twoParamVar4 γ V W c₀ c₁ w s)
      (V := fun w => twoParamVel4 γ V W c₀ c₁ w s)
      (W := fun w => twoParamVel4 γ V W c₀ c₁ w s)
      hlor_u.isSymm (ne_of_lt hlor_u.det_neg)
      (fun μ ν => contDiffOn_differentiableAt_qh hE (hg_sm μ ν) hu_E)
      (by filter_upwards [hE.mem_nhds hu_E] with z hz; exact (hg_lor z hz).isSymm)
      hα_d hT_d hT_d
    have hsym_pair := bilinForm4_symm_of_isSymm hlor_u.isSymm
      (twoParamVel4 γ V W c₀ c₁ u s)
      (covDerivCurveVec4 g (twoParamVar4 γ V W c₀ c₁ u s)
        (deriv (fun τ => twoParamVar4 γ V W c₀ c₁ τ s) u)
        (twoParamVel4 γ V W c₀ c₁ u s)
        (deriv (fun τ => twoParamVel4 γ V W c₀ c₁ τ s) u))
    unfold twoParamEnergy4 quadForm4
    exact hd.congr_deriv (by linarith)
  have hDuT_0 :
      covDerivCurveVec4 g (twoParamVar4 γ V W c₀ c₁ 0 s)
        (deriv (fun τ => twoParamVar4 γ V W c₀ c₁ τ s) 0)
        (twoParamVel4 γ V W c₀ c₁ 0 s)
        (deriv (fun τ => twoParamVel4 γ V W c₀ c₁ τ s) 0) =
      covDerivCurveVec4 g (γ s) (deriv γ s) (V s) (deriv V s) := by
    ext σ
    unfold covDerivCurveVec4
    rw [withLp_symm_apply4_qh, withLp_symm_apply4_qh, hα_0, hdα_0, hT_0, hdT_0]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hchr_symm_E (γ s) hgs_E σ ν α]
    ring
  have hγ_d_s := (contDiffOn_differentiableAt_qh isOpen_Ioo hγ_sm hs).hasDerivAt
  have hV_d_s := (contDiffOn_differentiableAt_qh isOpen_Ioo hV_sm hs).hasDerivAt
  have hW_d_s := (contDiffOn_differentiableAt_qh isOpen_Ioo hW_sm hs).hasDerivAt
  have hL_d_s := (contDiffOn_differentiableAt_qh isOpen_Ioo hγ'_sm hs).hasDerivAt
  have hVL_s : HasDerivAt (fun τ => bilinForm4 (g (γ τ)) (V τ) (deriv γ τ))
      (bilinForm4 (g (γ s)) (covDerivCurveVec4 g (γ s) (deriv γ s) (V s) (deriv V s))
        (deriv γ s)) s := by
    have hd := hasDerivAt_bilinForm4_covDerivCurveVec4 hlor_s.isSymm (ne_of_lt hlor_s.det_neg)
      (fun μ ν => contDiffOn_differentiableAt_qh hE (hg_sm μ ν) hgs_E)
      (by filter_upwards [hE.mem_nhds hgs_E] with z hz; exact (hg_lor z hz).isSymm)
      hγ_d_s hV_d_s hL_d_s
    refine hd.congr_deriv ?_
    rw [covDerivCurveVec4_self_eq_covAccelVec4, hγ_geod s hs]
    have h0 : bilinForm4 (g (γ s)) (V s) 0 = 0 := by unfold bilinForm4; simp
    rw [h0, add_zero]
  have hfirst_eq : deriv (fun u => twoParamEnergy4 g γ V W c₀ c₁ u s) 0 =
      2 * deriv (fun τ => bilinForm4 (g (γ τ)) (V τ) (deriv γ τ)) s := by
    rw [(hE_first_nhds.self_of_nhds).deriv, hDuT_0, hα_0, hT_0, hVL_s.deriv]
  have hα_d_0 : HasDerivAt (fun u => twoParamVar4 γ V W c₀ c₁ u s) (V s) 0 := by
    rw [← hdα_0]; exact (contDiffOn_differentiableAt_qh isOpen_Ioo hα_cd h0_in_u).hasDerivAt
  have hα'_d_0 : HasDerivAt (deriv (fun u => twoParamVar4 γ V W c₀ c₁ u s)) (W s) 0 := by
    rw [← hddα_0]
    exact (contDiffAt_differentiableAt_qh
      (contDiffAt_deriv_vec4_qh (hα_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_in_u)))).hasDerivAt
  have hT_d_0 : HasDerivAt (fun u => twoParamVel4 γ V W c₀ c₁ u s) (deriv V s) 0 := by
    rw [← hdT_0]; exact (contDiffOn_differentiableAt_qh isOpen_Ioo hT_s_cd h0_in_u).hasDerivAt
  have hT'_d_0 : HasDerivAt (deriv (fun u => twoParamVel4 γ V W c₀ c₁ u s)) (deriv W s) 0 := by
    rw [← hddT_0]
    exact (contDiffAt_differentiableAt_qh
      (contDiffAt_deriv_vec4_qh (hT_s_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_in_u)))).hasDerivAt
  have hchr_d_s : ∀ σ α ν : Fin 4,
      DifferentiableAt ℝ (fun y => christoffel4 g y σ α ν) (γ s) :=
    fun σ α ν => contDiffOn_differentiableAt_qh hE (hchr_sm σ α ν) hgs_E
  have hDuT_hd_0 : HasDerivAt
      (fun u => covDerivCurveVec4 g (twoParamVar4 γ V W c₀ c₁ u s)
        (deriv (fun τ => twoParamVar4 γ V W c₀ c₁ τ s) u)
        (twoParamVel4 γ V W c₀ c₁ u s)
        (deriv (fun τ => twoParamVel4 γ V W c₀ c₁ τ s) u))
      (covDerivCurveDerivVec4 g (γ s) (V s) (V s) (W s) (deriv γ s) (deriv V s) (deriv W s)) 0 := by
    have hd := hasDerivAt_covDerivCurveVec4_qh
      (fun σ α ν => by rw [hα_0]; exact hchr_d_s σ α ν)
      hα_d_0 hα'_d_0 hT_d_0 hT'_d_0
    rwa [hα_0, hdα_0, hT_0] at hd
  have hA_hd_s : HasDerivAt (fun τ => covDerivCurveVec4 g (γ τ) (V τ) (V τ) (W τ))
      (covDerivCurveDerivVec4 g (γ s) (deriv γ s) (V s) (deriv V s) (V s) (deriv V s)
        (deriv W s)) s :=
    hasDerivAt_covDerivCurveVec4_qh hchr_d_s hγ_d_s hV_d_s hV_d_s hW_d_s
  have hAL_s : HasDerivAt
      (fun τ => bilinForm4 (g (γ τ)) (covAccelVec4 g (γ τ) (V τ) (W τ)) (deriv γ τ))
      (bilinForm4 (g (γ s))
        (covDerivCurveVec4 g (γ s) (deriv γ s)
          (covDerivCurveVec4 g (γ s) (V s) (V s) (W s))
          (covDerivCurveDerivVec4 g (γ s) (deriv γ s) (V s) (deriv V s) (V s) (deriv V s)
            (deriv W s)))
        (deriv γ s)) s := by
    simp_rw [← covDerivCurveVec4_self_eq_covAccelVec4]
    have hd := hasDerivAt_bilinForm4_covDerivCurveVec4 hlor_s.isSymm (ne_of_lt hlor_s.det_neg)
      (fun μ ν => contDiffOn_differentiableAt_qh hE (hg_sm μ ν) hgs_E)
      (by filter_upwards [hE.mem_nhds hgs_E] with z hz; exact (hg_lor z hz).isSymm)
      hγ_d_s hA_hd_s hL_d_s
    refine hd.congr_deriv ?_
    rw [covDerivCurveVec4_self_eq_covAccelVec4 g (γ s) (deriv γ s) (deriv (deriv γ) s),
      hγ_geod s hs]
    have h0 : bilinForm4 (g (γ s)) (covDerivCurveVec4 g (γ s) (V s) (V s) (W s)) 0 = 0 := by
      unfold bilinForm4; simp only [vec4_zero_coord_qh, mul_zero, Finset.sum_const_zero]
    rw [h0, add_zero]
  have hpderiv_chr_symm : ∀ β σ α ν : Fin 4,
      pderiv4 β (fun z => christoffel4 g z σ α ν) (γ s) =
        pderiv4 β (fun z => christoffel4 g z σ ν α) (γ s) := by
    intro β σ α ν
    have hev : (fun z => christoffel4 g z σ α ν) =ᶠ[𝓝 (γ s)]
        (fun z => christoffel4 g z σ ν α) := by
      filter_upwards [hE.mem_nhds hgs_E] with z hz
      exact hchr_symm_E z hz σ α ν
    unfold pderiv4
    rw [hev.fderiv_eq]
  have hcomm_coord : ∀ σ : Fin 4,
      covDerivCurveVec4 g (γ s) (V s)
        (covDerivCurveVec4 g (γ s) (V s) (deriv γ s) (deriv V s))
        (covDerivCurveDerivVec4 g (γ s) (V s) (V s) (W s) (deriv γ s) (deriv V s) (deriv W s)) σ -
      covDerivCurveVec4 g (γ s) (deriv γ s)
        (covDerivCurveVec4 g (γ s) (V s) (V s) (W s))
        (covDerivCurveDerivVec4 g (γ s) (deriv γ s) (V s) (deriv V s) (V s) (deriv V s)
          (deriv W s)) σ =
      ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        riemann4 g (γ s) σ ρ μ ν * V s ρ * V s μ * deriv γ s ν :=
    fun σ => covDeriv_commutator_riemann_coord4 g (γ s) (deriv γ s) (V s) (W s)
      (deriv V s) (deriv W s) (hchr_symm_E (γ s) hgs_E) hpderiv_chr_symm σ
  have hev_dE : deriv (fun w => twoParamEnergy4 g γ V W c₀ c₁ w s) =ᶠ[𝓝 (0 : ℝ)]
      fun u => 2 * bilinForm4 (g (twoParamVar4 γ V W c₀ c₁ u s))
        (covDerivCurveVec4 g (twoParamVar4 γ V W c₀ c₁ u s)
          (deriv (fun τ => twoParamVar4 γ V W c₀ c₁ τ s) u)
          (twoParamVel4 γ V W c₀ c₁ u s)
          (deriv (fun τ => twoParamVel4 γ V W c₀ c₁ τ s) u))
        (twoParamVel4 γ V W c₀ c₁ u s) := by
    filter_upwards [hE_first_nhds] with u hu
    exact hu.deriv
  have hDuT_0_sym :
      covDerivCurveVec4 g (γ s) (V s) (deriv γ s) (deriv V s) =
      covDerivCurveVec4 g (γ s) (deriv γ s) (V s) (deriv V s) := by
    rw [← hDuT_0, hα_0, hdα_0, hT_0, hdT_0]
  have hd2_pair : HasDerivAt
      (fun u => bilinForm4 (g (twoParamVar4 γ V W c₀ c₁ u s))
        (covDerivCurveVec4 g (twoParamVar4 γ V W c₀ c₁ u s)
          (deriv (fun τ => twoParamVar4 γ V W c₀ c₁ τ s) u)
          (twoParamVel4 γ V W c₀ c₁ u s)
          (deriv (fun τ => twoParamVel4 γ V W c₀ c₁ τ s) u))
        (twoParamVel4 γ V W c₀ c₁ u s))
      (bilinForm4 (g (γ s))
        (covDerivCurveVec4 g (γ s) (V s)
          (covDerivCurveVec4 g (γ s) (V s) (deriv γ s) (deriv V s))
          (covDerivCurveDerivVec4 g (γ s) (V s) (V s) (W s) (deriv γ s) (deriv V s) (deriv W s)))
        (deriv γ s) +
        quadForm4 (g (γ s)) (covDerivCurveVec4 g (γ s) (deriv γ s) (V s) (deriv V s))) 0 := by
    have hlor0 : IsLorentzianMatrix4 (g (twoParamVar4 γ V W c₀ c₁ 0 s)) := by
      rw [hα_0]; exact hlor_s
    have hd := hasDerivAt_bilinForm4_covDerivCurveVec4
      (γ := fun w => twoParamVar4 γ V W c₀ c₁ w s)
      (V := fun w => covDerivCurveVec4 g (twoParamVar4 γ V W c₀ c₁ w s)
        (deriv (fun τ => twoParamVar4 γ V W c₀ c₁ τ s) w)
        (twoParamVel4 γ V W c₀ c₁ w s)
        (deriv (fun τ => twoParamVel4 γ V W c₀ c₁ τ s) w))
      (W := fun w => twoParamVel4 γ V W c₀ c₁ w s)
      hlor0.isSymm (ne_of_lt hlor0.det_neg)
      (fun μ ν => by rw [hα_0]; exact contDiffOn_differentiableAt_qh hE (hg_sm μ ν) hgs_E)
      (by rw [hα_0]; filter_upwards [hE.mem_nhds hgs_E] with z hz; exact (hg_lor z hz).isSymm)
      hα_d_0 hDuT_hd_0 hT_d_0
    have hDuT0_raw :
        covDerivCurveVec4 g (twoParamVar4 γ V W c₀ c₁ 0 s)
          (deriv (fun τ => twoParamVar4 γ V W c₀ c₁ τ s) 0)
          (twoParamVel4 γ V W c₀ c₁ 0 s)
          (deriv (fun τ => twoParamVel4 γ V W c₀ c₁ τ s) 0) =
        covDerivCurveVec4 g (γ s) (V s) (deriv γ s) (deriv V s) := by
      rw [hα_0, hdα_0, hT_0, hdT_0]
    refine hd.congr_deriv ?_
    rw [hDuT0_raw, hα_0, hT_0]
    congr 1
    unfold quadForm4
    rw [hDuT_0_sym]
  have hd2_tot : deriv (deriv (fun w => twoParamEnergy4 g γ V W c₀ c₁ w s)) 0 =
      2 * (bilinForm4 (g (γ s))
            (covDerivCurveVec4 g (γ s) (V s)
              (covDerivCurveVec4 g (γ s) (V s) (deriv γ s) (deriv V s))
              (covDerivCurveDerivVec4 g (γ s) (V s) (V s) (W s) (deriv γ s) (deriv V s)
                (deriv W s)))
            (deriv γ s) +
        quadForm4 (g (γ s)) (covDerivCurveVec4 g (γ s) (deriv γ s) (V s) (deriv V s))) :=
    ((hd2_pair.const_mul (2 : ℝ)).congr_of_eventuallyEq hev_dE).deriv
  have hbilin_comm :
      bilinForm4 (g (γ s))
        (covDerivCurveVec4 g (γ s) (V s)
          (covDerivCurveVec4 g (γ s) (V s) (deriv γ s) (deriv V s))
          (covDerivCurveDerivVec4 g (γ s) (V s) (V s) (W s) (deriv γ s) (deriv V s) (deriv W s)))
        (deriv γ s) =
      bilinForm4 (g (γ s))
        (covDerivCurveVec4 g (γ s) (deriv γ s)
          (covDerivCurveVec4 g (γ s) (V s) (V s) (W s))
          (covDerivCurveDerivVec4 g (γ s) (deriv γ s) (V s) (deriv V s) (V s) (deriv V s)
            (deriv W s)))
        (deriv γ s) +
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        g (γ s) α σ * riemann4 g (γ s) σ ρ μ ν *
          deriv γ s α * V s ρ * V s μ * deriv γ s ν := by
    have hgs_entry : ∀ α σ : Fin 4, g (γ s) σ α = g (γ s) α σ := by
      intro α σ
      have := congr_fun (congr_fun hlor_s.isSymm α) σ
      simpa [Matrix.transpose_apply] using this
    have hsub :
        bilinForm4 (g (γ s))
          (covDerivCurveVec4 g (γ s) (V s)
            (covDerivCurveVec4 g (γ s) (V s) (deriv γ s) (deriv V s))
            (covDerivCurveDerivVec4 g (γ s) (V s) (V s) (W s) (deriv γ s) (deriv V s)
              (deriv W s)))
          (deriv γ s) -
        bilinForm4 (g (γ s))
          (covDerivCurveVec4 g (γ s) (deriv γ s)
            (covDerivCurveVec4 g (γ s) (V s) (V s) (W s))
            (covDerivCurveDerivVec4 g (γ s) (deriv γ s) (V s) (deriv V s) (V s) (deriv V s)
              (deriv W s)))
          (deriv γ s) =
        ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          g (γ s) α σ * riemann4 g (γ s) σ ρ μ ν *
            deriv γ s α * V s ρ * V s μ * deriv γ s ν := by
      rw [← bilinForm4_sub_left_qh]
      unfold bilinForm4
      calc (∑ σ : Fin 4, ∑ α : Fin 4,
              g (γ s) σ α *
                (covDerivCurveVec4 g (γ s) (V s)
                  (covDerivCurveVec4 g (γ s) (V s) (deriv γ s) (deriv V s))
                  (covDerivCurveDerivVec4 g (γ s) (V s) (V s) (W s) (deriv γ s) (deriv V s)
                    (deriv W s)) σ -
                covDerivCurveVec4 g (γ s) (deriv γ s)
                  (covDerivCurveVec4 g (γ s) (V s) (V s) (W s))
                  (covDerivCurveDerivVec4 g (γ s) (deriv γ s) (V s) (deriv V s) (V s) (deriv V s)
                    (deriv W s)) σ) *
                deriv γ s α)
          = ∑ α : Fin 4, ∑ σ : Fin 4,
              g (γ s) α σ *
                (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                  riemann4 g (γ s) σ ρ μ ν * V s ρ * V s μ * deriv γ s ν) *
                deriv γ s α := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
              rw [hgs_entry α σ, hcomm_coord σ]
        _ = _ := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ρ _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ν _ => by ring
    linarith
  refine ⟨hfirst_eq, ?_⟩
  rw [hd2_tot, hbilin_comm, ← hAL_s.deriv]
  ring

namespace SmoothStationaryVacuumDOC4

variable (S : SmoothStationaryVacuumDOC4)

/-- Explicit `S.g`-orthonormal 2D screen `(w₁, w₂)` tangent to the asymptotic sphere
`S.endMap4 ({t₀} × S²_R)` (`R ≥ S.asympRadius`), represented by Euclidean tangent vectors
`u₁, u₂ ∈ y₀^⊥ ⊆ Vec3` with uniform norm bounds `9 / 10 ≤ ‖u_a‖ ≤ 11 / 10`. -/
lemma exists_sphere_orthonormal_screen
    {R : ℝ} (hR : S.asympRadius ≤ R) (t₀ : ℝ) {y₀ : Vec3} (hy₀ : ‖y₀‖ = R) :
    let z₀ := spacetimePoint4 t₀ y₀
    let p₀ := S.endMap4 z₀
    ∃ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ y₀ u₁ = 0 ∧
      @inner ℝ Vec3 _ y₀ u₂ = 0 ∧
      (9 / 10 : ℝ) ≤ ‖u₁‖ ∧ ‖u₁‖ ≤ 11 / 10 ∧
      (9 / 10 : ℝ) ≤ ‖u₂‖ ∧ ‖u₂‖ ≤ 11 / 10 ∧
      quadForm4 (S.g p₀) (fderiv ℝ S.endMap4 z₀ (spacetimePoint4 0 u₁)) = 1 ∧
      quadForm4 (S.g p₀) (fderiv ℝ S.endMap4 z₀ (spacetimePoint4 0 u₂)) = 1 ∧
      bilinForm4 (S.g p₀)
        (fderiv ℝ S.endMap4 z₀ (spacetimePoint4 0 u₁))
        (fderiv ℝ S.endMap4 z₀ (spacetimePoint4 0 u₂)) = 0 := by
  intro z₀ p₀
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hz₀_half : R / 2 < ‖spatialProj4 z₀‖ := by
    dsimp [z₀]; rw [spatialProj4_spacetimePoint4_e4, hy₀]; linarith
  obtain ⟨hz₀_end, hclose, _, _⟩ := S.g_end_far_bounds hR hz₀_half
  have hEnd_d : DifferentiableAt ℝ S.endMap4 z₀ :=
    ((S.contDiffOn_endMap4.contDiffAt
      ((isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)).mem_nhds
        hz₀_end)).of_le (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  have hsp_err : ∀ a b : Vec3,
      |bilinForm4 (S.g_end z₀) (spacetimePoint4 0 a) (spacetimePoint4 0 b) -
        @inner ℝ Vec3 _ a b| ≤ (1 / 200 : ℝ) * ‖a‖ * ‖b‖ := by
    intro a b
    have hsp1 : ∀ q : Vec3, (spacetimePoint4 0 q : Vec4) 1 = q 0 := fun _ => rfl
    have hsp2 : ∀ q : Vec3, (spacetimePoint4 0 q : Vec4) 2 = q 1 := fun _ => rfl
    have hsp3 : ∀ q : Vec3, (spacetimePoint4 0 q : Vec4) 3 = q 2 := fun _ => rfl
    have hη_eq : bilinForm4 minkowskiMat4 (spacetimePoint4 0 a) (spacetimePoint4 0 b) =
        @inner ℝ Vec3 _ a b := by
      unfold bilinForm4 minkowskiMat4
      rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.diagonal_apply,
        spacetimePoint4_zero_coord_e4, hsp1, hsp2, hsp3,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hdiff :
        bilinForm4 (S.g_end z₀) (spacetimePoint4 0 a) (spacetimePoint4 0 b) -
          @inner ℝ Vec3 _ a b =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (S.g_end z₀ i.succ j.succ - minkowskiMat4 i.succ j.succ) * a i * b j := by
      rw [← hη_eq]
      unfold bilinForm4
      simp only [Fin.sum_univ_four, Fin.sum_univ_three,
        spacetimePoint4_zero_coord_e4, hsp1, hsp2, hsp3]
      have hsucc0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
      have hsucc1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
      have hsucc2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
      rw [hsucc0, hsucc1, hsucc2]
      change _ = _
      ring
    rw [hdiff]
    calc |∑ i : Fin 3, ∑ j : Fin 3,
            (S.g_end z₀ i.succ j.succ - minkowskiMat4 i.succ j.succ) * a i * b j|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            |(S.g_end z₀ i.succ j.succ - minkowskiMat4 i.succ j.succ) * a i * b j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (1 / 2000 : ℝ) * ‖a‖ * ‖b‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hclose i.succ j.succ) (vec3_abs_coord_le_norm a i)
              (abs_nonneg _) (by norm_num))
            (vec3_abs_coord_le_norm b j) (abs_nonneg _)
            (mul_nonneg (by norm_num) (norm_nonneg a))
      _ = (9 / 2000 : ℝ) * ‖a‖ * ‖b‖ := by simp; ring
      _ ≤ (1 / 200 : ℝ) * ‖a‖ * ‖b‖ := by
          nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  -- Step 1: Build a Euclidean-orthonormal pair `(e1_0, e2_0)` in `y₀^⊥`
  have hex_e0 : ∃ e1_0 e2_0 : Vec3,
      @inner ℝ Vec3 _ y₀ e1_0 = 0 ∧ @inner ℝ Vec3 _ y₀ e2_0 = 0 ∧
      ‖e1_0‖ = 1 ∧ ‖e2_0‖ = 1 ∧ @inner ℝ Vec3 _ e1_0 e2_0 = 0 := by
    by_cases h01 : y₀ 0 = 0 ∧ y₀ 1 = 0
    · refine ⟨mkVec3 1 0 0, mkVec3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, h01.1]
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, h01.2]
      · rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, vec3_inner_eq_sum]
        simp [Fin.sum_univ_three]
      · rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, vec3_inner_eq_sum]
        simp [Fin.sum_univ_three]
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
    · have hρ_pos : 0 < Real.sqrt ((y₀ 0) ^ 2 + (y₀ 1) ^ 2) := by
        apply Real.sqrt_pos.mpr
        by_contra hle; push Not at hle
        have h0 : y₀ 0 = 0 := by nlinarith [sq_nonneg (y₀ 0), sq_nonneg (y₀ 1)]
        have h1 : y₀ 1 = 0 := by nlinarith [sq_nonneg (y₀ 0), sq_nonneg (y₀ 1)]
        exact h01 ⟨h0, h1⟩
      let ρ : ℝ := Real.sqrt ((y₀ 0) ^ 2 + (y₀ 1) ^ 2)
      have hρ_sq : ρ ^ 2 = (y₀ 0) ^ 2 + (y₀ 1) ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hy_sq : (y₀ 0) ^ 2 + (y₀ 1) ^ 2 + (y₀ 2) ^ 2 = R ^ 2 := by
        have h1 := vec3_sum_coord_sq y₀
        rw [hy₀] at h1
        simpa [Fin.sum_univ_three, add_assoc] using h1
      let e1_0 : Vec3 := mkVec3 (-y₀ 1 / ρ) (y₀ 0 / ρ) 0
      let e2_0 : Vec3 := mkVec3 (-(y₀ 0 * y₀ 2) / (ρ * R)) (-(y₀ 1 * y₀ 2) / (ρ * R)) (ρ / R)
      refine ⟨e1_0, e2_0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]
        simp only [Fin.sum_univ_three, e1_0, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [ne_of_gt hρ_pos]; ring
      · rw [vec3_inner_eq_sum]
        simp only [Fin.sum_univ_three, e2_0, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [ne_of_gt hρ_pos, ne_of_gt hR_pos]
        rw [hρ_sq]; ring
      · have hsq1 : ‖e1_0‖ ^ 2 = 1 := by
          rw [← vec3_sum_coord_sq]
          simp only [Fin.sum_univ_three, e1_0, mkVec3_zero, mkVec3_one, mkVec3_two]
          have h1 : (-y₀ 1 / ρ) ^ 2 + (y₀ 0 / ρ) ^ 2 + (0 : ℝ) ^ 2 =
              ((y₀ 0) ^ 2 + (y₀ 1) ^ 2) * (1 / ρ) ^ 2 := by ring
          rw [h1, ← hρ_sq, ← mul_pow, mul_one_div_cancel (ne_of_gt hρ_pos), one_pow]
        nlinarith [norm_nonneg e1_0]
      · have hsq2 : ‖e2_0‖ ^ 2 = 1 := by
          rw [← vec3_sum_coord_sq]
          simp only [Fin.sum_univ_three, e2_0, mkVec3_zero, mkVec3_one, mkVec3_two]
          have hρR_ne : ρ * R ≠ 0 := mul_ne_zero (ne_of_gt hρ_pos) (ne_of_gt hR_pos)
          have hne : (ρ * R) ^ 2 ≠ 0 := pow_ne_zero 2 hρR_ne
          have hmul :
              ((-(y₀ 0 * y₀ 2) / (ρ * R)) ^ 2 + (-(y₀ 1 * y₀ 2) / (ρ * R)) ^ 2 +
                (ρ / R) ^ 2) * (ρ * R) ^ 2 = 1 * (ρ * R) ^ 2 := by
            have hc1 : (-(y₀ 0 * y₀ 2) / (ρ * R)) * (ρ * R) = -(y₀ 0 * y₀ 2) :=
              div_mul_cancel₀ _ hρR_ne
            have hc2 : (-(y₀ 1 * y₀ 2) / (ρ * R)) * (ρ * R) = -(y₀ 1 * y₀ 2) :=
              div_mul_cancel₀ _ hρR_ne
            have hc3 : (ρ / R) * (ρ * R) = ρ ^ 2 := by
              calc (ρ / R) * (ρ * R) = ρ * ((ρ / R) * R) := by ring
                _ = ρ ^ 2 := by rw [div_mul_cancel₀ _ (ne_of_gt hR_pos)]; ring
            calc ((-(y₀ 0 * y₀ 2) / (ρ * R)) ^ 2 + (-(y₀ 1 * y₀ 2) / (ρ * R)) ^ 2 +
                    (ρ / R) ^ 2) * (ρ * R) ^ 2
                = ((-(y₀ 0 * y₀ 2) / (ρ * R)) * (ρ * R)) ^ 2 +
                  ((-(y₀ 1 * y₀ 2) / (ρ * R)) * (ρ * R)) ^ 2 +
                  ((ρ / R) * (ρ * R)) ^ 2 := by ring
              _ = ((y₀ 0) ^ 2 + (y₀ 1) ^ 2) * (y₀ 2) ^ 2 + ρ ^ 2 * ρ ^ 2 := by
                  rw [hc1, hc2, hc3]; ring
              _ = ρ ^ 2 * ((y₀ 0) ^ 2 + (y₀ 1) ^ 2 + (y₀ 2) ^ 2) := by
                  rw [← hρ_sq]; ring
              _ = 1 * (ρ * R) ^ 2 := by rw [hy_sq]; ring
          exact mul_right_cancel₀ hne hmul
        nlinarith [norm_nonneg e2_0]
      · rw [vec3_inner_eq_sum]
        simp only [Fin.sum_univ_three, e1_0, e2_0, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [ne_of_gt hρ_pos, ne_of_gt hR_pos]; ring
  obtain ⟨e1_0, e2_0, hy_e1, hy_e2, hn_e1, hn_e2, he12_0⟩ := hex_e0
  let q₁ : ℝ := quadForm4 (S.g_end z₀) (spacetimePoint4 0 e1_0)
  have hq₁_err : |q₁ - 1| ≤ 1 / 200 := by
    have h1 := hsp_err e1_0 e1_0
    have h2 : @inner ℝ Vec3 _ e1_0 e1_0 = 1 := by
      rw [real_inner_self_eq_norm_sq, hn_e1]; norm_num
    rw [h2, hn_e1] at h1
    simpa [q₁, quadForm4] using h1
  have hq₁_pos : 0 < q₁ := by linarith [(abs_le.mp hq₁_err).1]
  let u₁ : Vec3 := (1 / Real.sqrt q₁) • e1_0
  have hy_u₁ : @inner ℝ Vec3 _ y₀ u₁ = 0 := by
    dsimp [u₁]; rw [real_inner_smul_right, hy_e1, mul_zero]
  have hu₁_norm_eq : ‖u₁‖ = 1 / Real.sqrt q₁ := by
    dsimp [u₁]; rw [norm_smul, Real.norm_eq_abs, hn_e1, mul_one,
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hq₁_pos))]
  have hu₁_lo : (9 / 10 : ℝ) ≤ ‖u₁‖ := by
    rw [hu₁_norm_eq, le_div_iff₀ (Real.sqrt_pos.mpr hq₁_pos)]
    have h1 : Real.sqrt q₁ ≤ 10 / 9 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 9)]
      exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hq₁_err).2])
    linarith
  have hu₁_hi : ‖u₁‖ ≤ 11 / 10 := by
    rw [hu₁_norm_eq, div_le_iff₀ (Real.sqrt_pos.mpr hq₁_pos)]
    have h1 : (10 / 11 : ℝ) ≤ Real.sqrt q₁ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 11)]
      exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hq₁_err).1])
    linarith
  have hsp_smul : ∀ (c : ℝ) (a : Vec3),
      spacetimePoint4 0 (c • a) = c • spacetimePoint4 0 a := by
    intro c a; ext μ
    cases μ using Fin.cases with
    | zero => simp [spacetimePoint4_zero_coord_e4]
    | succ i => simp [spacetimePoint4_succ_coord_e4]
  have hsp_sub : ∀ a b : Vec3,
      spacetimePoint4 0 (a - b) = spacetimePoint4 0 a - spacetimePoint4 0 b := by
    intro a b; ext μ
    cases μ using Fin.cases with
    | zero => simp [spacetimePoint4_zero_coord_e4]
    | succ i => simp [spacetimePoint4_succ_coord_e4]
  have hu₁_quad : quadForm4 (S.g_end z₀) (spacetimePoint4 0 u₁) = 1 := by
    dsimp [u₁]; rw [hsp_smul]
    unfold quadForm4
    rw [bilinForm4_smul_left_qh, bilinForm4_smul_right_qh]
    change (1 / Real.sqrt q₁) * ((1 / Real.sqrt q₁) * q₁) = 1
    have hsq : Real.sqrt q₁ * Real.sqrt q₁ = q₁ := Real.mul_self_sqrt hq₁_pos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hq₁_pos)]
    linarith
  let β₁₂ : ℝ := bilinForm4 (S.g_end z₀) (spacetimePoint4 0 u₁) (spacetimePoint4 0 e2_0)
  have hβ₁₂_abs : |β₁₂| ≤ 11 / 2000 := by
    have h1 := hsp_err u₁ e2_0
    have h0 : @inner ℝ Vec3 _ u₁ e2_0 = 0 := by
      dsimp [u₁]; rw [real_inner_smul_left, he12_0, mul_zero]
    rw [h0, sub_zero, hn_e2, mul_one] at h1
    exact h1.trans (by linarith [hu₁_hi])
  let u₂_raw : Vec3 := e2_0 - β₁₂ • u₁
  have hy_u₂_raw : @inner ℝ Vec3 _ y₀ u₂_raw = 0 := by
    dsimp [u₂_raw]; rw [inner_sub_right, real_inner_smul_right, hy_e2, hy_u₁]; ring
  have horth_raw :
      bilinForm4 (S.g_end z₀) (spacetimePoint4 0 u₁) (spacetimePoint4 0 u₂_raw) = 0 := by
    have hsp_u2 : spacetimePoint4 0 u₂_raw =
        spacetimePoint4 0 e2_0 - β₁₂ • spacetimePoint4 0 u₁ := by
      change spacetimePoint4 0 (e2_0 - β₁₂ • u₁) = _
      rw [hsp_sub, hsp_smul]
    rw [hsp_u2]
    have hgs_z₀ := S.g_end_isSymm hz₀_end
    rw [bilinForm4_symm_of_isSymm hgs_z₀, bilinForm4_sub_left_qh,
      bilinForm4_smul_left_qh, bilinForm4_symm_of_isSymm hgs_z₀ (spacetimePoint4 0 e2_0)]
    change β₁₂ - β₁₂ * quadForm4 (S.g_end z₀) (spacetimePoint4 0 u₁) = 0
    rw [hu₁_quad]; ring
  have hu₂_raw_norm_sq :
      ‖u₂_raw‖ ^ 2 = 1 + β₁₂ ^ 2 * ‖u₁‖ ^ 2 := by
    dsimp only [u₂_raw]
    have he21 : @inner ℝ Vec3 _ e2_0 u₁ = 0 := by
      dsimp [u₁]; rw [real_inner_smul_right, real_inner_comm, he12_0, mul_zero]
    rw [norm_sub_sq_real, real_inner_smul_right, he21, mul_zero, mul_zero, sub_zero,
      hn_e2, norm_smul, Real.norm_eq_abs]
    ring_nf; rw [sq_abs]; ring
  have hu₂_raw_lo : (98 / 100 : ℝ) ≤ ‖u₂_raw‖ := by
    have h1 : (1 : ℝ) ≤ ‖u₂_raw‖ ^ 2 := by
      rw [hu₂_raw_norm_sq]
      linarith [mul_nonneg (sq_nonneg β₁₂) (sq_nonneg ‖u₁‖)]
    have hrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_one, Real.sqrt_sq (norm_nonneg _)] at hrt
    linarith
  have hu₂_raw_hi : ‖u₂_raw‖ ≤ 102 / 100 := by
    have hβ_sq : β₁₂ ^ 2 ≤ (11 / 2000 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.mp hβ₁₂_abs).1]) (abs_le.mp hβ₁₂_abs).2
    have hu1_sq : ‖u₁‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u₁]) hu₁_hi
    have h1 : ‖u₂_raw‖ ^ 2 ≤ (102 / 100 : ℝ) ^ 2 := by
      rw [hu₂_raw_norm_sq]
      nlinarith [mul_le_mul hβ_sq hu1_sq (sq_nonneg _) (by norm_num)]
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at hrt
  let q₂ : ℝ := quadForm4 (S.g_end z₀) (spacetimePoint4 0 u₂_raw)
  have hq₂_err : |q₂ - ‖u₂_raw‖ ^ 2| ≤ (1 / 200 : ℝ) * ‖u₂_raw‖ ^ 2 := by
    have h1 := hsp_err u₂_raw u₂_raw
    rw [real_inner_self_eq_norm_sq] at h1
    simpa [q₂, quadForm4, sq, mul_assoc] using h1
  have hq₂_lo : (9 / 10 : ℝ) ≤ q₂ := by
    have h1 := (abs_le.mp hq₂_err).1
    have hsq : (98 / 100 : ℝ) ^ 2 ≤ ‖u₂_raw‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u₂_raw]) hu₂_raw_lo
    linarith
  have hq₂_hi : q₂ ≤ 11 / 10 := by
    have h1 := (abs_le.mp hq₂_err).2
    have hsq : ‖u₂_raw‖ ^ 2 ≤ (102 / 100 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u₂_raw]) hu₂_raw_hi
    linarith
  have hq₂_pos : 0 < q₂ := by linarith
  let u₂ : Vec3 := (1 / Real.sqrt q₂) • u₂_raw
  have hy_u₂ : @inner ℝ Vec3 _ y₀ u₂ = 0 := by
    dsimp [u₂]; rw [real_inner_smul_right, hy_u₂_raw, mul_zero]
  have hu₂_norm_eq : ‖u₂‖ = ‖u₂_raw‖ / Real.sqrt q₂ := by
    dsimp [u₂]; rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hq₂_pos)), one_div_mul_eq_div]
  have hu₂_lo : (9 / 10 : ℝ) ≤ ‖u₂‖ := by
    rw [hu₂_norm_eq, le_div_iff₀ (Real.sqrt_pos.mpr hq₂_pos)]
    have hrt : Real.sqrt q₂ ≤ Real.sqrt (11 / 10) := Real.sqrt_le_sqrt hq₂_hi
    have h11 : Real.sqrt (11 / 10) ≤ 108 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 108 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hu₂_hi : ‖u₂‖ ≤ 11 / 10 := by
    rw [hu₂_norm_eq, div_le_iff₀ (Real.sqrt_pos.mpr hq₂_pos)]
    have hrt : Real.sqrt (9 / 10) ≤ Real.sqrt q₂ := Real.sqrt_le_sqrt hq₂_lo
    have h9 : (94 / 100 : ℝ) ≤ Real.sqrt (9 / 10) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 94 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hu₂_quad : quadForm4 (S.g_end z₀) (spacetimePoint4 0 u₂) = 1 := by
    dsimp [u₂]; rw [hsp_smul]
    unfold quadForm4
    rw [bilinForm4_smul_left_qh, bilinForm4_smul_right_qh]
    change (1 / Real.sqrt q₂) * ((1 / Real.sqrt q₂) * q₂) = 1
    have hsq : Real.sqrt q₂ * Real.sqrt q₂ = q₂ := Real.mul_self_sqrt hq₂_pos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hq₂_pos)]
    linarith
  have hu₁₂_orth :
      bilinForm4 (S.g_end z₀) (spacetimePoint4 0 u₁) (spacetimePoint4 0 u₂) = 0 := by
    have hsp_u2n : spacetimePoint4 0 u₂ =
        (1 / Real.sqrt q₂) • spacetimePoint4 0 u₂_raw := hsp_smul _ _
    rw [hsp_u2n, bilinForm4_smul_right_qh, horth_raw, mul_zero]
  refine ⟨u₁, u₂, hy_u₁, hy_u₂, hu₁_lo, hu₁_hi, hu₂_lo, hu₂_hi, ?_, ?_, ?_⟩
  · unfold quadForm4
    rw [← pullbackSym2_4_bilinForm4_eq hEnd_d]
    exact hu₁_quad
  · unfold quadForm4
    rw [← pullbackSym2_4_bilinForm4_eq hEnd_d]
    exact hu₂_quad
  · rw [← pullbackSym2_4_bilinForm4_eq hEnd_d]
    exact hu₁₂_orth

/-- Endpoint competitor curve on the asymptotic sphere `S.endMap4 ({t₀ - ½ α_t τ²} × S²_R)`. -/
def sphereEndCurve4 (R t₀ α_t : ℝ) (y₀ u : Vec3) (τ : ℝ) : Vec4 :=
  S.endMap4 (spacetimePoint4 (t₀ - (1 / 2 : ℝ) * α_t * τ ^ 2)
    ((R / Real.sqrt (R ^ 2 + τ ^ 2 * ‖u‖ ^ 2)) • (y₀ + τ • u)))

/-- **Sphere Endpoint Second-Fundamental-Form Bounds**:
along `c = S.sphereEndCurve4 R t₀ α_t y₀ u` (`‖y₀‖ = R ≥ S.asympRadius`, `⟪y₀, u⟫ = 0`,
`9 / 10 ≤ ‖u‖ ≤ 11 / 10`):
* `c` is `C^∞` on `ℝ`, stays on `S.endMap4 ({t₀ - ½ α_t τ²} × S²_R)`, and satisfies
  `c 0 = S.endMap4 (t₀, y₀)` and `deriv c 0 = d(S.endMap4)(0, u)`,
* for any sphere-orthogonal future-directed `g_end`-null vector `v` at `(t₀, y₀)`:
  - inward (`⟪y₀, spatialProj4 v⟫ ≤ 0`) with `α_t = 0` yields `g(D_τ c'(0), d(endMap4) v) > 0`,
  - outward (`0 ≤ ⟪y₀, spatialProj4 v⟫`) with `α_t = 1 / (10 * R)` yields
    `g(D_τ c'(0), d(endMap4) v) < 0`. -/
theorem sphere_curve_covAccel_bounds
    {R : ℝ} (hR : S.asympRadius ≤ R) (t₀ : ℝ)
    {y₀ u : Vec3} (hy₀ : ‖y₀‖ = R) (hyu : @inner ℝ Vec3 _ y₀ u = 0)
    (hu_lo : (9 / 10 : ℝ) ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 11 / 10) :
    (∀ α_t : ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (S.sphereEndCurve4 R t₀ α_t y₀ u) ∧
      (∀ τ : ℝ,
        ‖(R / Real.sqrt (R ^ 2 + τ ^ 2 * ‖u‖ ^ 2)) • (y₀ + τ • u)‖ = R) ∧
      S.sphereEndCurve4 R t₀ α_t y₀ u 0 = S.endMap4 (spacetimePoint4 t₀ y₀) ∧
      deriv (S.sphereEndCurve4 R t₀ α_t y₀ u) 0 =
        fderiv ℝ S.endMap4 (spacetimePoint4 t₀ y₀) (spacetimePoint4 0 u)) ∧
    (∀ {v : Vec4},
      0 < v 0 →
      quadForm4 (S.g_end (spacetimePoint4 t₀ y₀)) v = 0 →
      (∀ w : Vec3, @inner ℝ Vec3 _ y₀ w = 0 →
        bilinForm4 (S.g_end (spacetimePoint4 t₀ y₀)) v (spacetimePoint4 0 w) = 0) →
      ((@inner ℝ Vec3 _ y₀ (spatialProj4 v) ≤ 0 →
        0 < bilinForm4 (S.g (S.endMap4 (spacetimePoint4 t₀ y₀)))
          (covAccelVec4 S.g (S.endMap4 (spacetimePoint4 t₀ y₀))
            (deriv (S.sphereEndCurve4 R t₀ 0 y₀ u) 0)
            (deriv (deriv (S.sphereEndCurve4 R t₀ 0 y₀ u)) 0))
          (fderiv ℝ S.endMap4 (spacetimePoint4 t₀ y₀) v)) ∧
       (0 ≤ @inner ℝ Vec3 _ y₀ (spatialProj4 v) →
        bilinForm4 (S.g (S.endMap4 (spacetimePoint4 t₀ y₀)))
          (covAccelVec4 S.g (S.endMap4 (spacetimePoint4 t₀ y₀))
            (deriv (S.sphereEndCurve4 R t₀ (1 / (10 * R)) y₀ u) 0)
            (deriv (deriv (S.sphereEndCurve4 R t₀ (1 / (10 * R)) y₀ u)) 0))
          (fderiv ℝ S.endMap4 (spacetimePoint4 t₀ y₀) v) < 0))) := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  let z₀ : Vec4 := spacetimePoint4 t₀ y₀
  have hz₀_half : R / 2 < ‖spatialProj4 z₀‖ := by
    dsimp [z₀]; rw [spatialProj4_spacetimePoint4_e4, hy₀]; linarith
  obtain ⟨hz₀_end, hclose, _, hchr⟩ := S.g_end_far_bounds hR hz₀_half
  have hU_end_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hEnd_d : DifferentiableAt ℝ S.endMap4 z₀ :=
    ((S.contDiffOn_endMap4.contDiffAt (hU_end_open.mem_nhds hz₀_end)).of_le
      (by simp)).differentiableAt (one_ne_zero : (1 : ℕ∞ω) ≠ 0)
  let radScale : ℝ → ℝ := fun τ => R / Real.sqrt (R ^ 2 + τ ^ 2 * ‖u‖ ^ 2)
  let y_curve : ℝ → Vec3 := fun τ => radScale τ • (y₀ + τ • u)
  have hrad_pos : ∀ τ : ℝ, 0 < R ^ 2 + τ ^ 2 * ‖u‖ ^ 2 :=
    fun τ => add_pos_of_pos_of_nonneg (sq_pos_of_pos hR_pos) (by positivity)
  have hy_curve_norm : ∀ τ : ℝ, ‖y_curve τ‖ = R := by
    intro τ
    dsimp [y_curve, radScale]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR_pos (Real.sqrt_pos.mpr (hrad_pos τ)))]
    have hnorm_add : ‖y₀ + τ • u‖ = Real.sqrt (R ^ 2 + τ ^ 2 * ‖u‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (y₀ + τ • u))]
      congr 1
      rw [norm_add_sq_real, real_inner_smul_right, hyu, mul_zero, mul_zero, add_zero,
        hy₀, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm_add, div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (hrad_pos τ)))]
  let η : ℝ → ℝ → Vec4 := fun α_t τ =>
    spacetimePoint4 (t₀ - (1 / 2 : ℝ) * α_t * τ ^ 2) (y_curve τ)
  have hrad_cd : ContDiff ℝ (⊤ : ℕ∞) radScale := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    dsimp [radScale]
    have hid_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => w) τ := contDiffAt_id
    have hpoly : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => R ^ 2 + w ^ 2 * ‖u‖ ^ 2) τ :=
      (contDiffAt_const (c := R ^ 2)).add
        ((hid_at.pow 2).mul (contDiffAt_const (c := ‖u‖ ^ 2)))
    have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => Real.sqrt (R ^ 2 + w ^ 2 * ‖u‖ ^ 2)) τ :=
      (Real.contDiffAt_sqrt (ne_of_gt (hrad_pos τ))).comp τ hpoly
    exact (contDiffAt_const (c := R)).div hsqrt (ne_of_gt (Real.sqrt_pos.mpr (hrad_pos τ)))
  have hid_all : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => τ) := contDiff_id
  have hy_cd : ContDiff ℝ (⊤ : ℕ∞) y_curve :=
    hrad_cd.smul ((contDiff_const (c := y₀)).add (hid_all.smul (contDiff_const (c := u))))
  have hη_cd : ∀ α_t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (η α_t) := by
    intro α_t
    have ht_cd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => t₀ - (1 / 2 : ℝ) * α_t * τ ^ 2) :=
      (contDiff_const (c := t₀)).sub
        ((contDiff_const (c := (1 / 2 : ℝ) * α_t)).mul (hid_all.pow 2))
    exact contDiff_spacetimePoint4_e4.comp (ht_cd.prodMk hy_cd)
  have hη_mem_end : ∀ α_t τ : ℝ, η α_t τ ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    intro α_t τ
    change ‖y_curve τ‖ > S.R_end
    rw [hy_curve_norm τ]
    have h1 : 2 * S.R_end + 2 ≤ R := (le_max_left _ _).trans hR
    linarith [S.R_end_pos]
  have hc_cd : ∀ α_t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (S.sphereEndCurve4 R t₀ α_t y₀ u) := by
    intro α_t
    rw [contDiff_iff_contDiffAt]
    intro τ
    change ContDiffAt ℝ (⊤ : ℕ∞) (S.endMap4 ∘ η α_t) τ
    exact (S.contDiffOn_endMap4.contDiffAt
      (hU_end_open.mem_nhds (hη_mem_end α_t τ))).comp τ (hη_cd α_t).contDiffAt
  have hrad_0 : radScale 0 = 1 := by
    dsimp [radScale]
    simp [Real.sqrt_sq hR_pos.le, ne_of_gt hR_pos]
  have hη_0 : ∀ α_t : ℝ, η α_t 0 = z₀ := by
    intro α_t
    dsimp [η, y_curve, z₀]
    rw [hrad_0]
    simp
  have hrad_hd : ∀ τ : ℝ,
      HasDerivAt radScale
        (-(R * τ * ‖u‖ ^ 2) / (Real.sqrt (R ^ 2 + τ ^ 2 * ‖u‖ ^ 2)) ^ 3) τ := by
    intro τ
    dsimp [radScale]
    let f_in : ℝ → ℝ := fun w => R ^ 2 + w ^ 2 * ‖u‖ ^ 2
    have hfin_pos : 0 < f_in τ := hrad_pos τ
    have hfin_hd : HasDerivAt f_in (2 * τ * ‖u‖ ^ 2) τ := by
      have hp : HasDerivAt (fun w : ℝ => w * w) (τ + τ) τ :=
        ((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).congr_deriv (by ring)
      have hfn : f_in = fun w : ℝ => R ^ 2 + (w * w) * ‖u‖ ^ 2 := funext fun w => by ring
      rw [hfn]
      exact ((hasDerivAt_const τ (R ^ 2)).add (hp.mul_const (‖u‖ ^ 2))).congr_deriv (by ring)
    have hsqrt_hd : HasDerivAt (fun w => Real.sqrt (f_in w))
        ((2 * τ * ‖u‖ ^ 2) / (2 * Real.sqrt (f_in τ))) τ := by
      have hc := (Real.hasDerivAt_sqrt (ne_of_gt hfin_pos)).comp τ hfin_hd
      change HasDerivAt (fun w => Real.sqrt (f_in w)) _ τ at hc
      exact hc.congr_deriv (by ring)
    have hdiv_hd := (hasDerivAt_const τ R).div hsqrt_hd
      (ne_of_gt (Real.sqrt_pos.mpr hfin_pos))
    refine hdiv_hd.congr_deriv ?_
    have hrt_pos : 0 < Real.sqrt (f_in τ) := Real.sqrt_pos.mpr hfin_pos
    field_simp [ne_of_gt hrt_pos]
    ring
  have hrad_d0 : HasDerivAt radScale 0 0 := by
    simpa using hrad_hd 0
  have hrad_dd0 : HasDerivAt (deriv radScale) (-(‖u‖ ^ 2 / R ^ 2)) 0 := by
    have hev : deriv radScale =ᶠ[𝓝 (0 : ℝ)]
        fun τ => -(R * τ * ‖u‖ ^ 2) / (Real.sqrt (R ^ 2 + τ ^ 2 * ‖u‖ ^ 2)) ^ 3 :=
      Filter.Eventually.of_forall fun τ => (hrad_hd τ).deriv
    let num : ℝ → ℝ := fun τ => -(R * τ * ‖u‖ ^ 2)
    let den : ℝ → ℝ := fun τ => (Real.sqrt (R ^ 2 + τ ^ 2 * ‖u‖ ^ 2)) ^ 3
    have hnum_0 : num 0 = 0 := by dsimp [num]; ring
    have hden_0 : den 0 = R ^ 3 := by
      dsimp [den]; simp [Real.sqrt_sq hR_pos.le]
    have hnum_hd : HasDerivAt num (-(R * ‖u‖ ^ 2)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => (R * ‖u‖ ^ 2) * τ) (R * ‖u‖ ^ 2) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_mul (R * ‖u‖ ^ 2)).congr_deriv (by ring)
      have hfn : num = fun τ : ℝ => -((R * ‖u‖ ^ 2) * τ) := funext fun τ => by ring
      rw [hfn]; exact h1.neg
    have hden_diff : DifferentiableAt ℝ den 0 := by
      dsimp [den]
      have hpoly : DifferentiableAt ℝ (fun w : ℝ => R ^ 2 + w ^ 2 * ‖u‖ ^ 2) 0 := by
        fun_prop
      exact ((Real.hasDerivAt_sqrt (ne_of_gt (hrad_pos 0))).differentiableAt.comp 0 hpoly).pow 3
    have hquot := hnum_hd.div hden_diff.hasDerivAt (by rw [hden_0]; positivity)
    refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hnum_0, hden_0, zero_mul, sub_zero]
    field_simp [ne_of_gt hR_pos]
  have hη_hd : ∀ (α_t τ : ℝ),
      HasDerivAt (η α_t)
        (spacetimePoint4 (-α_t * τ)
          (deriv radScale τ • (y₀ + τ • u) + radScale τ • u)) τ := by
    intro α_t τ
    rw [vec4_hasDerivAt_iff_coords]
    intro μ
    cases μ using Fin.cases with
    | zero =>
        simp only [η, spacetimePoint4_zero_coord_e4]
        have hp : HasDerivAt (fun w : ℝ => w * w) (τ + τ) τ :=
          ((hasDerivAt_id' τ).mul (hasDerivAt_id' τ)).congr_deriv (by ring)
        have hfn : (fun w : ℝ => t₀ - (1 / 2 : ℝ) * α_t * w ^ 2) =
            fun w : ℝ => t₀ - ((1 / 2 : ℝ) * α_t) * (w * w) := funext fun w => by ring
        rw [hfn]
        exact ((hasDerivAt_const τ t₀).sub (hp.const_mul ((1 / 2 : ℝ) * α_t))).congr_deriv
          (by ring)
    | succ i =>
        simp only [η, y_curve, spacetimePoint4_succ_coord_e4]
        change HasDerivAt (fun w : ℝ => radScale w * (y₀ i + w * u i))
          (deriv radScale τ * (y₀ i + τ * u i) + radScale τ * u i) τ
        have h1 : HasDerivAt radScale (deriv radScale τ) τ := (hrad_hd τ).deriv ▸ hrad_hd τ
        have h2 : HasDerivAt (fun w : ℝ => y₀ i + w * u i) (u i) τ :=
          ((hasDerivAt_const τ (y₀ i)).add
            ((hasDerivAt_id' τ).mul_const (u i))).congr_deriv (by ring)
        exact h1.mul h2
  have hη_d0 : ∀ α_t : ℝ, deriv (η α_t) 0 = spacetimePoint4 0 u := by
    intro α_t
    rw [(hη_hd α_t 0).deriv, hrad_d0.deriv, hrad_0]
    simp
  have hη_dd0 : ∀ α_t : ℝ,
      deriv (deriv (η α_t)) 0 =
        spacetimePoint4 (-α_t) ((-(‖u‖ ^ 2 / R ^ 2)) • y₀) := by
    intro α_t
    have hev : deriv (η α_t) =ᶠ[𝓝 (0 : ℝ)]
        fun τ => spacetimePoint4 (-α_t * τ)
          (deriv radScale τ • (y₀ + τ • u) + radScale τ • u) :=
      Filter.Eventually.of_forall fun τ => (hη_hd α_t τ).deriv
    have hrhs_hd : HasDerivAt
        (fun τ => spacetimePoint4 (-α_t * τ)
          (deriv radScale τ • (y₀ + τ • u) + radScale τ • u))
        (spacetimePoint4 (-α_t) ((-(‖u‖ ^ 2 / R ^ 2)) • y₀)) 0 := by
      rw [vec4_hasDerivAt_iff_coords]
      intro μ
      cases μ using Fin.cases with
      | zero =>
          simp only [spacetimePoint4_zero_coord_e4]
          exact ((hasDerivAt_id' (0 : ℝ)).const_mul (-α_t)).congr_deriv (by ring)
      | succ i =>
          simp only [spacetimePoint4_succ_coord_e4]
          change HasDerivAt
            (fun τ : ℝ => deriv radScale τ * (y₀ i + τ * u i) + radScale τ * u i)
            (-(‖u‖ ^ 2 / R ^ 2) * y₀ i) 0
          have hlin : HasDerivAt (fun τ : ℝ => y₀ i + τ * u i) (u i) 0 :=
            ((hasDerivAt_const (0 : ℝ) (y₀ i)).add
              ((hasDerivAt_id' (0 : ℝ)).mul_const (u i))).congr_deriv (by ring)
          have h1 := hrad_dd0.mul hlin
          have h2 := hrad_d0.mul_const (u i)
          refine (h1.add h2).congr_deriv ?_
          rw [hrad_d0.deriv]
          ring
    exact (hrhs_hd.congr_of_eventuallyEq hev).deriv
  have hc_0_and_d0 : ∀ α_t : ℝ,
      S.sphereEndCurve4 R t₀ α_t y₀ u 0 = S.endMap4 z₀ ∧
      deriv (S.sphereEndCurve4 R t₀ α_t y₀ u) 0 =
        fderiv ℝ S.endMap4 z₀ (spacetimePoint4 0 u) := by
    intro α_t
    refine ⟨by dsimp [sphereEndCurve4]; exact congrArg S.endMap4 (hη_0 α_t), ?_⟩
    have h1 : HasDerivAt (η α_t) (spacetimePoint4 0 u) 0 := by
      have hd := hη_hd α_t 0
      exact hd.congr_deriv (by rw [← hd.deriv, hη_d0 α_t])
    have h2 : HasFDerivAt S.endMap4 (fderiv ℝ S.endMap4 z₀) (η α_t 0) := by
      rw [hη_0 α_t]; exact hEnd_d.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).deriv
  refine ⟨fun α_t => ⟨hc_cd α_t, hy_curve_norm, (hc_0_and_d0 α_t).1, (hc_0_and_d0 α_t).2⟩, ?_⟩
  intro v hv0 hnull horth
  obtain ⟨_, _, hv_bd, _, _⟩ := S.g_end_null_vel_and_energy_bounds hR hz₀_half hv0 hnull
  have hrad_abs := S.g_end_null_orth_sphere_radial_abs hR hy₀ hv0 hnull horth
  have hcov_approx : ∀ α_t : ℝ, |α_t| ≤ 1 / (10 * R) →
      |bilinForm4 (S.g_end z₀)
          (covAccelVec4 S.g_end z₀ (deriv (η α_t) 0) (deriv (deriv (η α_t)) 0)) v -
        (α_t * v 0 - (‖u‖ ^ 2 / R ^ 2) * @inner ℝ Vec3 _ y₀ (spatialProj4 v))| ≤
      (3 / 10 : ℝ) * (v 0 / R) := by
    intro α_t hα_bd
    let a_vec : Vec4 := spacetimePoint4 (-α_t) ((-(‖u‖ ^ 2 / R ^ 2)) • y₀)
    let u_vec : Vec4 := spacetimePoint4 0 u
    let Γ_vec : Vec4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
      ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 S.g_end z₀ σ α ν * u_vec α * u_vec ν
    have hcov_split :
        covAccelVec4 S.g_end z₀ (deriv (η α_t) 0) (deriv (deriv (η α_t)) 0) =
          a_vec + Γ_vec := by
      rw [hη_d0 α_t, hη_dd0 α_t]
      ext σ
      change (covAccelVec4 S.g_end z₀ u_vec a_vec) σ = a_vec σ + Γ_vec σ
      dsimp [covAccelVec4, Γ_vec]
    rw [hcov_split, bilinForm4_add_left_qh]
    have hη_pair :
        bilinForm4 minkowskiMat4 a_vec v =
          α_t * v 0 - (‖u‖ ^ 2 / R ^ 2) * @inner ℝ Vec3 _ y₀ (spatialProj4 v) := by
      have ha0 : a_vec 0 = -α_t := rfl
      have ha1 : a_vec 1 = -(‖u‖ ^ 2 / R ^ 2) * y₀ 0 := rfl
      have ha2 : a_vec 2 = -(‖u‖ ^ 2 / R ^ 2) * y₀ 1 := rfl
      have ha3 : a_vec 3 = -(‖u‖ ^ 2 / R ^ 2) * y₀ 2 := rfl
      have hv1 : (spatialProj4 v) 0 = v 1 := rfl
      have hv2 : (spatialProj4 v) 1 = v 2 := rfl
      have hv3 : (spatialProj4 v) 2 = v 3 := rfl
      unfold bilinForm4 minkowskiMat4
      rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.diagonal_apply,
        ha0, ha1, ha2, ha3, hv1, hv2, hv3,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]
      ring
    have ha_coord_bd : ∀ μ : Fin 4, |a_vec μ| ≤ (121 / 100 : ℝ) / R := by
      intro μ
      cases μ using Fin.cases with
      | zero =>
          change |-α_t| ≤ (121 / 100 : ℝ) / R
          rw [abs_neg]
          refine hα_bd.trans ?_
          rw [div_le_div_iff₀ (by positivity) hR_pos]
          linarith
      | succ i =>
          change |-(‖u‖ ^ 2 / R ^ 2) * y₀ i| ≤ (121 / 100 : ℝ) / R
          rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg ‖u‖),
            abs_of_pos (sq_pos_of_pos hR_pos)]
          have hyi : |y₀ i| ≤ R := by rw [← hy₀]; exact vec3_abs_coord_le_norm y₀ i
          have hu_sq : ‖u‖ ^ 2 ≤ 121 / 100 := by
            have h1 : ‖u‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg u]) hu_hi
            linarith
          calc (‖u‖ ^ 2 / R ^ 2) * |y₀ i|
              ≤ ((121 / 100 : ℝ) / R ^ 2) * R :=
                mul_le_mul (div_le_div_of_nonneg_right hu_sq (sq_nonneg R))
                  hyi (abs_nonneg _) (by positivity)
            _ = (121 / 100 : ℝ) / R := by field_simp [ne_of_gt hR_pos]
    have herr_a :
        |bilinForm4 (S.g_end z₀) a_vec v - bilinForm4 minkowskiMat4 a_vec v| ≤
          (2 / 100 : ℝ) * (v 0 / R) := by
      have hsub :
          bilinForm4 (S.g_end z₀) a_vec v - bilinForm4 minkowskiMat4 a_vec v =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            (S.g_end z₀ μ ν - minkowskiMat4 μ ν) * a_vec μ * v ν := by
        unfold bilinForm4
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hsub]
      calc |∑ μ : Fin 4, ∑ ν : Fin 4,
              (S.g_end z₀ μ ν - minkowskiMat4 μ ν) * a_vec μ * v ν|
          ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
              |(S.g_end z₀ μ ν - minkowskiMat4 μ ν) * a_vec μ * v ν| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4,
              (1 / 2000 : ℝ) * ((121 / 100 : ℝ) / R) * ((11 / 10 : ℝ) * v 0) := by
            refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul
              (mul_le_mul (hclose μ ν) (ha_coord_bd μ) (abs_nonneg _) (by norm_num))
              (hv_bd ν) (abs_nonneg _) (by positivity)
        _ = (10648 / 1000000 : ℝ) * (v 0 / R) := by
            simp; field_simp [ne_of_gt hR_pos]; ring
        _ ≤ (2 / 100 : ℝ) * (v 0 / R) :=
            mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hv0.le hR_pos.le)
    have hR_caf : 4000 * S.C_af ≤ R := by
      have h1 : 4000 * (S.C_af + 1) ≤ R := (le_max_right _ _).trans hR
      linarith
    have hchr_R : ∀ σ α ν : Fin 4, |christoffel4 S.g_end z₀ σ α ν| ≤ (3 / 1000 : ℝ) / R := by
      intro σ α ν
      have h1 : |christoffel4 S.g_end z₀ σ α ν| ≤ 12 * S.C_af / R ^ 2 := by
        have h := hchr σ α ν
        dsimp [z₀] at h
        rwa [spatialProj4_spacetimePoint4_e4, hy₀] at h
      refine h1.trans ?_
      rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) hR_pos]
      nlinarith [hR_caf, hR_pos]
    have hu_coord_bd : ∀ α : Fin 4, |u_vec α| ≤ 11 / 10 := by
      intro α
      cases α using Fin.cases with
      | zero => change |(0 : ℝ)| ≤ 11 / 10; norm_num
      | succ i =>
          change |u i| ≤ 11 / 10
          exact (vec3_abs_coord_le_norm u i).trans hu_hi
    have hΓ_coord_bd : ∀ σ : Fin 4, |Γ_vec σ| ≤ (6 / 100 : ℝ) / R := by
      intro σ
      change |∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 S.g_end z₀ σ α ν * u_vec α * u_vec ν| ≤
        (6 / 100 : ℝ) / R
      calc |∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 S.g_end z₀ σ α ν * u_vec α * u_vec ν|
          ≤ ∑ α : Fin 4, ∑ ν : Fin 4, |christoffel4 S.g_end z₀ σ α ν * u_vec α * u_vec ν| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _α : Fin 4, ∑ _ν : Fin 4,
              ((3 / 1000 : ℝ) / R) * (11 / 10 : ℝ) * (11 / 10 : ℝ) := by
            refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun ν _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul
              (mul_le_mul (hchr_R σ α ν) (hu_coord_bd α) (abs_nonneg _) (by positivity))
              (hu_coord_bd ν) (abs_nonneg _) (by positivity)
        _ = (5808 / 100000 : ℝ) / R := by
            simp; field_simp [ne_of_gt hR_pos]; ring
        _ ≤ (6 / 100 : ℝ) / R :=
            div_le_div_of_nonneg_right (by norm_num) hR_pos.le
    have herr_Γ : |bilinForm4 (S.g_end z₀) Γ_vec v| ≤ (28 / 100 : ℝ) * (v 0 / R) := by
      have hsplit_Γ :
          bilinForm4 (S.g_end z₀) Γ_vec v =
          bilinForm4 minkowskiMat4 Γ_vec v +
            ∑ σ : Fin 4, ∑ τ : Fin 4,
              (S.g_end z₀ σ τ - minkowskiMat4 σ τ) * Γ_vec σ * v τ := by
        unfold bilinForm4
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ => by ring
      have hη_Γ : |bilinForm4 minkowskiMat4 Γ_vec v| ≤ (264 / 1000 : ℝ) * (v 0 / R) := by
        have hdiag :
            bilinForm4 minkowskiMat4 Γ_vec v =
            -Γ_vec 0 * v 0 + Γ_vec 1 * v 1 + Γ_vec 2 * v 2 + Γ_vec 3 * v 3 := by
          unfold bilinForm4 minkowskiMat4
          simp only [Fin.sum_univ_four, Matrix.diagonal_apply,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.reduceEq, ↓reduceIte]
          ring
        rw [hdiag]
        have hterm_bd : ∀ σ : Fin 4, |Γ_vec σ * v σ| ≤ (66 / 1000 : ℝ) * (v 0 / R) := by
          intro σ
          rw [abs_mul]
          calc |Γ_vec σ| * |v σ|
              ≤ ((6 / 100 : ℝ) / R) * ((11 / 10 : ℝ) * v 0) :=
                mul_le_mul (hΓ_coord_bd σ) (hv_bd σ) (abs_nonneg _) (by positivity)
            _ = (66 / 1000 : ℝ) * (v 0 / R) := by field_simp [ne_of_gt hR_pos]; ring
        have h0 := hterm_bd 0
        have h1 := hterm_bd 1
        have h2 := hterm_bd 2
        have h3 := hterm_bd 3
        have hneg0 : |-Γ_vec 0 * v 0| = |Γ_vec 0 * v 0| := by rw [neg_mul, abs_neg]
        calc |-Γ_vec 0 * v 0 + Γ_vec 1 * v 1 + Γ_vec 2 * v 2 + Γ_vec 3 * v 3|
            ≤ |-Γ_vec 0 * v 0 + Γ_vec 1 * v 1 + Γ_vec 2 * v 2| + |Γ_vec 3 * v 3| :=
              abs_add_le _ _
          _ ≤ |-Γ_vec 0 * v 0 + Γ_vec 1 * v 1| + |Γ_vec 2 * v 2| + |Γ_vec 3 * v 3| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ |-Γ_vec 0 * v 0| + |Γ_vec 1 * v 1| + |Γ_vec 2 * v 2| + |Γ_vec 3 * v 3| :=
              add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ ≤ (264 / 1000 : ℝ) * (v 0 / R) := by rw [hneg0]; linarith
      have hpert_Γ :
          |∑ σ : Fin 4, ∑ τ : Fin 4,
              (S.g_end z₀ σ τ - minkowskiMat4 σ τ) * Γ_vec σ * v τ| ≤
            (16 / 1000 : ℝ) * (v 0 / R) := by
        calc |∑ σ : Fin 4, ∑ τ : Fin 4,
                (S.g_end z₀ σ τ - minkowskiMat4 σ τ) * Γ_vec σ * v τ|
            ≤ ∑ σ : Fin 4, ∑ τ : Fin 4,
                |(S.g_end z₀ σ τ - minkowskiMat4 σ τ) * Γ_vec σ * v τ| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _σ : Fin 4, ∑ _τ : Fin 4,
                (1 / 2000 : ℝ) * ((6 / 100 : ℝ) / R) * ((11 / 10 : ℝ) * v 0) := by
              refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul
                (mul_le_mul (hclose σ τ) (hΓ_coord_bd σ) (abs_nonneg _) (by norm_num))
                (hv_bd τ) (abs_nonneg _) (by positivity)
          _ = (528 / 1000000 : ℝ) * (v 0 / R) := by
              simp; field_simp [ne_of_gt hR_pos]; ring
          _ ≤ (16 / 1000 : ℝ) * (v 0 / R) :=
              mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hv0.le hR_pos.le)
      rw [hsplit_Γ]
      exact (abs_add_le _ _).trans (by linarith)
    rw [← hη_pair]
    calc |(bilinForm4 (S.g_end z₀) a_vec v + bilinForm4 (S.g_end z₀) Γ_vec v) -
            bilinForm4 minkowskiMat4 a_vec v|
        = |(bilinForm4 (S.g_end z₀) a_vec v - bilinForm4 minkowskiMat4 a_vec v) +
            bilinForm4 (S.g_end z₀) Γ_vec v| := by ring_nf
      _ ≤ |bilinForm4 (S.g_end z₀) a_vec v - bilinForm4 minkowskiMat4 a_vec v| +
            |bilinForm4 (S.g_end z₀) Γ_vec v| := abs_add_le _ _
      _ ≤ (2 / 100 : ℝ) * (v 0 / R) + (28 / 100 : ℝ) * (v 0 / R) := add_le_add herr_a herr_Γ
      _ = (3 / 10 : ℝ) * (v 0 / R) := by ring
  have hpb_eq : ∀ α_t : ℝ,
      bilinForm4 (S.g (S.endMap4 z₀))
        (covAccelVec4 S.g (S.endMap4 z₀)
          (deriv (S.sphereEndCurve4 R t₀ α_t y₀ u) 0)
          (deriv (deriv (S.sphereEndCurve4 R t₀ α_t y₀ u)) 0))
        (fderiv ℝ S.endMap4 z₀ v) =
      bilinForm4 (S.g_end z₀)
        (covAccelVec4 S.g_end z₀ (deriv (η α_t) 0) (deriv (deriv (η α_t)) 0)) v := by
    intro α_t
    have h1 := pullback_covAccel_pair_eq4 S.isOpen_exteriorDomain hU_end_open
      S.contDiffOn_endMap4 S.endMap4_maps_exterior
      (fun μ ν => S.vacuum.smooth μ ν)
      (fun x hx => S.vacuum.lorentzian x hx)
      (hη_cd α_t).contDiffAt
      (by rw [hη_0 α_t]; exact hz₀_end)
      (by rw [hη_0 α_t]; exact S.jacobianMat4_endMap4_det_ne_zero hz₀_end) v
    have hfn : S.endMap4 ∘ η α_t = S.sphereEndCurve4 R t₀ α_t y₀ u := rfl
    change bilinForm4 (S.g_end (η α_t 0))
        (covAccelVec4 S.g_end (η α_t 0) (deriv (η α_t) 0) (deriv (deriv (η α_t)) 0)) v =
      bilinForm4 (S.g ((S.endMap4 ∘ η α_t) 0))
        (covAccelVec4 S.g ((S.endMap4 ∘ η α_t) 0)
          (deriv (S.endMap4 ∘ η α_t) 0) (deriv (deriv (S.endMap4 ∘ η α_t)) 0))
        (fderiv ℝ S.endMap4 (η α_t 0) v) at h1
    rw [hfn, hη_0 α_t, (hc_0_and_d0 α_t).1] at h1
    exact h1.symm
  have hu_sq_lo : (81 / 100 : ℝ) ≤ ‖u‖ ^ 2 := by
    have h1 : (9 / 10 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u]) hu_lo
    linarith
  have hv0_div_R_pos : 0 < v 0 / R := div_pos hv0 hR_pos
  constructor
  · intro hin
    rw [hpb_eq 0]
    have hrad_neg : @inner ℝ Vec3 _ y₀ (spatialProj4 v) / R ≤ -(95 / 100 : ℝ) * v 0 := by
      have hnonpos : @inner ℝ Vec3 _ y₀ (spatialProj4 v) / R ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hin hR_pos.le
      rw [abs_of_nonpos hnonpos] at hrad_abs
      linarith
    have hmain_lo :
        (76 / 100 : ℝ) * (v 0 / R) ≤
          0 * v 0 - (‖u‖ ^ 2 / R ^ 2) * @inner ℝ Vec3 _ y₀ (spatialProj4 v) := by
      have hrew :
          0 * v 0 - (‖u‖ ^ 2 / R ^ 2) * @inner ℝ Vec3 _ y₀ (spatialProj4 v) =
            (‖u‖ ^ 2 / R) * (-(@inner ℝ Vec3 _ y₀ (spatialProj4 v) / R)) := by
        field_simp [ne_of_gt hR_pos]; ring
      rw [hrew]
      have h1 : (95 / 100 : ℝ) * v 0 ≤ -(@inner ℝ Vec3 _ y₀ (spatialProj4 v) / R) := by
        linarith
      calc (76 / 100 : ℝ) * (v 0 / R)
          ≤ ((81 / 100 : ℝ) * (95 / 100 : ℝ)) * (v 0 / R) :=
            mul_le_mul_of_nonneg_right (by norm_num) hv0_div_R_pos.le
        _ = ((81 / 100 : ℝ) / R) * ((95 / 100 : ℝ) * v 0) := by ring
        _ ≤ (‖u‖ ^ 2 / R) * (-(@inner ℝ Vec3 _ y₀ (spatialProj4 v) / R)) :=
            mul_le_mul (div_le_div_of_nonneg_right hu_sq_lo hR_pos.le) h1
              (by positivity) (by positivity)
    have herr := (abs_le.mp (hcov_approx 0 (by rw [abs_zero]; positivity))).1
    linarith
  · intro hout
    rw [hpb_eq (1 / (10 * R))]
    have hrad_pos_v : (95 / 100 : ℝ) * v 0 ≤ @inner ℝ Vec3 _ y₀ (spatialProj4 v) / R := by
      have hnonneg : 0 ≤ @inner ℝ Vec3 _ y₀ (spatialProj4 v) / R :=
        div_nonneg hout hR_pos.le
      rwa [abs_of_nonneg hnonneg] at hrad_abs
    have hmain_hi :
        (1 / (10 * R)) * v 0 - (‖u‖ ^ 2 / R ^ 2) * @inner ℝ Vec3 _ y₀ (spatialProj4 v) ≤
          -(66 / 100 : ℝ) * (v 0 / R) := by
      have hrew1 : (1 / (10 * R)) * v 0 = (10 / 100 : ℝ) * (v 0 / R) := by ring
      have hrew2 :
          (‖u‖ ^ 2 / R ^ 2) * @inner ℝ Vec3 _ y₀ (spatialProj4 v) =
            (‖u‖ ^ 2 / R) * (@inner ℝ Vec3 _ y₀ (spatialProj4 v) / R) := by
        field_simp [ne_of_gt hR_pos]
      have hprod :
          (76 / 100 : ℝ) * (v 0 / R) ≤
            (‖u‖ ^ 2 / R) * (@inner ℝ Vec3 _ y₀ (spatialProj4 v) / R) := by
        calc (76 / 100 : ℝ) * (v 0 / R)
            ≤ ((81 / 100 : ℝ) * (95 / 100 : ℝ)) * (v 0 / R) :=
              mul_le_mul_of_nonneg_right (by norm_num) hv0_div_R_pos.le
          _ = ((81 / 100 : ℝ) / R) * ((95 / 100 : ℝ) * v 0) := by ring
          _ ≤ (‖u‖ ^ 2 / R) * (@inner ℝ Vec3 _ y₀ (spatialProj4 v) / R) :=
              mul_le_mul (div_le_div_of_nonneg_right hu_sq_lo hR_pos.le) hrad_pos_v
                (by positivity) (by positivity)
      rw [hrew1, hrew2]
      linarith
    have hα_ok : |1 / (10 * R)| ≤ 1 / (10 * R) := by
      rw [abs_of_pos (by positivity)]
    have herr := (abs_le.mp (hcov_approx (1 / (10 * R)) hα_ok)).2
    linarith

end SmoothStationaryVacuumDOC4

/-! ### 2B-3. Sphere-to-Sphere Flight-Time No-Go via Integral-Absorbed Vacuum Second Variation -/

lemma spacetimePoint4_zero_coord_qh (t : ℝ) (y : Vec3) :
    (spacetimePoint4 t y : Vec4) 0 = t := rfl

lemma spacetimePoint4_succ_coord_qh (t : ℝ) (y : Vec3) (i : Fin 3) :
    (spacetimePoint4 t y : Vec4) i.succ = y i := rfl

lemma spatialProj4_sub_norm_le_of_coord_le_qh {pt : Vec4} {y₀ : Vec3} {C : ℝ} (hC : 0 < C)
    (hbd : ∀ i : Fin 3, |pt i.succ - y₀ i| ≤ C) :
    ‖spatialProj4 pt - y₀‖ ≤ 3 * C := by
  have hsq : ‖spatialProj4 pt - y₀‖ ^ 2 ≤ (3 * C) ^ 2 := by
    rw [← vec3_sum_coord_sq, Fin.sum_univ_three]
    have hp0 : (spatialProj4 pt - y₀) 0 = pt (Fin.succ 0) - y₀ 0 := rfl
    have hp1 : (spatialProj4 pt - y₀) 1 = pt (Fin.succ 1) - y₀ 1 := rfl
    have hp2 : (spatialProj4 pt - y₀) 2 = pt (Fin.succ 2) - y₀ 2 := rfl
    rw [hp0, hp1, hp2]
    have h0 : (pt (Fin.succ 0) - y₀ 0) ^ 2 ≤ C ^ 2 := sq_le_sq.mpr ((hbd 0).trans (le_abs_self C))
    have h1 : (pt (Fin.succ 1) - y₀ 1) ^ 2 ≤ C ^ 2 := sq_le_sq.mpr ((hbd 1).trans (le_abs_self C))
    have h2 : (pt (Fin.succ 2) - y₀ 2) ^ 2 ≤ C ^ 2 := sq_le_sq.mpr ((hbd 2).trans (le_abs_self C))
    nlinarith
  nlinarith [norm_nonneg (spatialProj4 pt - y₀), hC]

lemma bilinForm4_close_minkowski_diff_qh
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ μ ν : Fin 4, |M μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000)
    (u w : Vec4) :
    |bilinForm4 M u w - bilinForm4 minkowskiMat4 u w| ≤
      (1 / 2000 : ℝ) * (∑ μ : Fin 4, |u μ|) * (∑ ν : Fin 4, |w ν|) := by
  have h1 : bilinForm4 M u w - bilinForm4 minkowskiMat4 u w =
      ∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν - minkowskiMat4 μ ν) * u μ * w ν := by
    unfold bilinForm4
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [h1]
  calc |∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν - minkowskiMat4 μ ν) * u μ * w ν|
      ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |(M μ ν - minkowskiMat4 μ ν) * u μ * w ν| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, (1 / 2000 : ℝ) * |u μ| * |w ν| := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hclose μ ν) le_rfl (abs_nonneg _) (by norm_num))
          le_rfl (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
    _ = (1 / 2000 : ℝ) * (∑ μ : Fin 4, |u μ|) * (∑ ν : Fin 4, |w ν|) := by
        simp only [Fin.sum_univ_four]; ring

lemma minkowski_pair_spacetimePoint4_zero_qh (v : Vec4) (y : Vec3) :
    bilinForm4 minkowskiMat4 v (spacetimePoint4 0 y) =
      @inner ℝ Vec3 _ y (spatialProj4 v) := by
  unfold bilinForm4
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [minkowskiMat4, Matrix.diagonal_apply, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceEq, ↓reduceIte, dotProduct, star_trivial]
  have h0 : (spacetimePoint4 0 y : Vec4) 0 = 0 := rfl
  have h1 : (spacetimePoint4 0 y : Vec4) 1 = y 0 := rfl
  have h2 : (spacetimePoint4 0 y : Vec4) 2 = y 1 := rfl
  have h3 : (spacetimePoint4 0 y : Vec4) 3 = y 2 := rfl
  have hv1 : (spatialProj4 v) 0 = v 1 := rfl
  have hv2 : (spatialProj4 v) 1 = v 2 := rfl
  have hv3 : (spatialProj4 v) 2 = v 3 := rfl
  rw [h0, h1, h2, h3, hv1, hv2, hv3]; ring

lemma minkowski_quad_spacetimePoint4_zero_qh (y : Vec3) :
    quadForm4 minkowskiMat4 (spacetimePoint4 0 y) = ‖y‖ ^ 2 := by
  unfold quadForm4
  rw [minkowski_pair_spacetimePoint4_zero_qh, spatialProj4_spacetimePoint4_e4,
    real_inner_self_eq_norm_sq]

lemma sum_abs_spacetimePoint4_zero_le_qh (y : Vec3) :
    ∑ ν : Fin 4, |(spacetimePoint4 0 y : Vec4) ν| ≤ 3 * ‖y‖ := by
  rw [Fin.sum_univ_four]
  have h0 : (spacetimePoint4 0 y : Vec4) 0 = 0 := rfl
  have h1 : (spacetimePoint4 0 y : Vec4) 1 = y 0 := rfl
  have h2 : (spacetimePoint4 0 y : Vec4) 2 = y 1 := rfl
  have h3 : (spacetimePoint4 0 y : Vec4) 3 = y 2 := rfl
  rw [h0, h1, h2, h3, abs_zero]
  have b0 := vec3_abs_coord_le_norm y 0
  have b1 := vec3_abs_coord_le_norm y 1
  have b2 := vec3_abs_coord_le_norm y 2
  linarith

/-- Elementary tube neighborhood around `{0} × [0, 1]` inside any open set `O ⊆ ℝ × ℝ`. -/
lemma exists_thickened_tube_zero_prod_Icc
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ Ioo (-δ) δ ×ˢ Ioo (-δ) (1 + δ) ⊆ O := by
  by_cases hOc : Oᶜ.Nonempty
  · let K : Set (ℝ × ℝ) := ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) 1
    have hK_comp : IsCompact K := isCompact_singleton.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, 0), rfl, ⟨le_rfl, zero_le_one⟩⟩
    obtain ⟨p_min, hp_min_K, hp_min⟩ :=
      hK_comp.exists_isMinOn hK_ne (Metric.continuous_infDist_pt Oᶜ).continuousOn
    let d : ℝ := Metric.infDist p_min Oᶜ
    have hd_pos : 0 < d :=
      (hO.isClosed_compl.notMem_iff_infDist_pos hOc).mp (fun hmem => hmem (hsub hp_min_K))
    let δ : ℝ := min (δ₀ / 2) (d / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos hd_pos)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    have hδ_lt_d : δ < d := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd_pos)
    refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
    rintro ⟨u, s⟩ ⟨⟨hu1, hu2⟩, ⟨hs1, hs2⟩⟩
    dsimp only at hu1 hu2 hs1 hs2
    let s_proj : ℝ := max 0 (min 1 s)
    have hs_proj_Icc : s_proj ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩
    have hq_K : ((0 : ℝ), s_proj) ∈ K := ⟨rfl, hs_proj_Icc⟩
    have hd_le_q : d ≤ Metric.infDist ((0 : ℝ), s_proj) Oᶜ := hp_min hq_K
    have hdist_u : dist (0 : ℝ) u < δ := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_lt]
      exact ⟨hu1, hu2⟩
    have hdist_s : dist s_proj s < δ := by
      rw [Real.dist_eq]
      dsimp [s_proj]
      rcases le_total 1 s with h1s | h_le1
      · rw [min_eq_left h1s, max_eq_right zero_le_one, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right h_le1]
        rcases le_total 0 s with h0s | hs0
        · rw [max_eq_right h0s, sub_self, abs_zero]
          exact hδ_pos
        · rw [max_eq_left hs0, zero_sub, abs_neg, abs_lt]
          exact ⟨hs1, by linarith⟩
    have hdist_lt : dist ((0 : ℝ), s_proj) (u, s) < d := by
      rw [Prod.dist_eq]
      exact lt_trans (max_lt hdist_u hdist_s) hδ_lt_d
    by_contra hnotO
    have hnotO' : (u, s) ∈ Oᶜ := hnotO
    have hle := Metric.infDist_le_dist_of_mem (x := ((0 : ℝ), s_proj)) hnotO'
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hOc
    refine ⟨δ₀ / 2, half_pos hδ₀, half_lt_self hδ₀, ?_⟩
    rw [hOc]
    exact Set.subset_univ _

/-- Smooth parallel transport along `γ : (a, b) → E` (`a < 0`, `1 < b`) with prescribed value
`e 1 = v₁` at `s = 1`, obtained by reversing `exists_parallel_transport_along_curve4`. -/
lemma exists_parallel_transport_from_one4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {γ : ℝ → Vec4} (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo a b))
    (hγ_maps : MapsTo γ (Ioo a b) E)
    (v₁ : Vec4) :
    ∃ (δ : ℝ) (e : ℝ → Vec4),
      0 < δ ∧ a < -δ ∧ 1 + δ < b ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e (Ioo (-δ) (1 + δ)) ∧
      e 1 = v₁ ∧
      (∀ s ∈ Ioo (-δ) (1 + δ),
        covDerivCurveVec4 g (γ s) (deriv γ s) (e s) (deriv e s) = 0) := by
  let rev : ℝ → ℝ := fun u => 1 - u
  have hrev_cd : ContDiff ℝ (⊤ : ℕ∞) rev := contDiff_const.sub contDiff_id
  have hrev_maps : MapsTo rev (Ioo (1 - b) (1 - a)) (Ioo a b) := by
    intro u hu; exact ⟨by dsimp [rev]; linarith [hu.2], by dsimp [rev]; linarith [hu.1]⟩
  let γ_rev : ℝ → Vec4 := fun u => γ (1 - u)
  have hγ_rev_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ_rev (Ioo (1 - b) (1 - a)) :=
    hγ_sm.comp hrev_cd.contDiffOn hrev_maps
  have hγ_rev_maps : MapsTo γ_rev (Ioo (1 - b) (1 - a)) E := hγ_maps.comp hrev_maps
  obtain ⟨δ, e_rev, hδ_pos, ha_δ, hb_δ, he_rev_sm, he_rev_0, he_rev_par⟩ :=
    exists_parallel_transport_along_curve4 hE hg_sm hg_lor
      (a := 1 - b) (b := 1 - a) (by linarith) (by linarith) hγ_rev_sm hγ_rev_maps v₁
  let e : ℝ → Vec4 := fun s => e_rev (1 - s)
  have hrev_δ : MapsTo rev (Ioo (-δ) (1 + δ)) (Ioo (-δ) (1 + δ)) := by
    intro s hs; exact ⟨by dsimp [rev]; linarith [hs.2], by dsimp [rev]; linarith [hs.1]⟩
  have he_sm : ContDiffOn ℝ (⊤ : ℕ∞) e (Ioo (-δ) (1 + δ)) :=
    he_rev_sm.comp hrev_cd.contDiffOn hrev_δ
  refine ⟨δ, e, hδ_pos, by linarith, by linarith, he_sm, ?_, ?_⟩
  · change e_rev (1 - 1) = v₁
    rw [sub_self, he_rev_0]
  · intro s hs
    have hu_δ : 1 - s ∈ Ioo (-δ) (1 + δ) := hrev_δ hs
    have hs_ab : s ∈ Ioo a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hrev_hd : ∀ t : ℝ, HasDerivAt rev (-1 : ℝ) t := fun t => by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hγ_d : HasDerivAt γ (deriv γ s) s :=
      (contDiffOn_differentiableAt_qh isOpen_Ioo hγ_sm hs_ab).hasDerivAt
    have hγ_rev_d : deriv γ_rev (1 - s) = -deriv γ s := by
      have hγ_d_u : HasDerivAt γ (deriv γ (1 - (1 - s))) (rev (1 - s)) := by
        have h1 : rev (1 - s) = s := by dsimp [rev]; ring
        rw [h1]
        simpa [sub_sub_cancel] using hγ_d
      have hcomp := HasDerivAt.scomp (1 - s) hγ_d_u (hrev_hd (1 - s))
      rw [sub_sub_cancel, neg_one_smul] at hcomp
      exact hcomp.deriv
    have he_d : deriv e s = -deriv e_rev (1 - s) := by
      have he_rev_d : HasDerivAt e_rev (deriv e_rev (1 - s)) (rev s) :=
        (contDiffOn_differentiableAt_qh isOpen_Ioo he_rev_sm hu_δ).hasDerivAt
      have hcomp := HasDerivAt.scomp s he_rev_d (hrev_hd s)
      rw [neg_one_smul] at hcomp
      exact hcomp.deriv
    have hpar := he_rev_par (1 - s) hu_δ
    ext σ
    have hpar_σ : covDerivCurveVec4 g (γ_rev (1 - s)) (deriv γ_rev (1 - s))
        (e_rev (1 - s)) (deriv e_rev (1 - s)) σ = 0 := by
      rw [hpar]; rfl
    have hγ_rev_pt : γ_rev (1 - s) = γ s := by dsimp [γ_rev]; ring_nf
    rw [hγ_rev_pt, hγ_rev_d] at hpar_σ
    rw [he_d]
    unfold covDerivCurveVec4 at hpar_σ ⊢
    rw [withLp_symm_apply4_qh] at hpar_σ ⊢
    have hlin :
        (-deriv e_rev (1 - s)) σ +
          ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ s) σ α ν * deriv γ s α * e s ν =
        -(deriv e_rev (1 - s) σ +
          ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ s) σ α ν * (-deriv γ s) α *
            e_rev (1 - s) ν) := by
      dsimp [e]
      change -(deriv e_rev (1 - s) σ) +
          ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ s) σ α ν * deriv γ s α * e_rev (1 - s) ν =
        -(deriv e_rev (1 - s) σ +
          ∑ α : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ s) σ α ν * -(deriv γ s α) * e_rev (1 - s) ν)
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [hlin, hpar_σ, neg_zero]
    rfl

/-- Smooth antiderivative `R_int : (-δ, 1 + δ) → ℝ` (`R_int 0 = 0`, `R_int' = r`) of any smooth
scalar function `r : (a, b) → ℝ` (`a < 0`, `1 < b`), constructed directly from
`exists_linear_ode_on_open_cover_unit4` without measure-theoretic integration. -/
lemma exists_smooth_antideriv_unit4
    {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    {r : ℝ → ℝ} (hr : ContDiffOn ℝ (⊤ : ℕ∞) r (Ioo a b)) :
    ∃ (δ : ℝ) (R_int : ℝ → ℝ),
      0 < δ ∧ a < -δ ∧ 1 + δ < b ∧
      ContDiffOn ℝ (⊤ : ℕ∞) R_int (Ioo (-δ) (1 + δ)) ∧
      R_int 0 = 0 ∧
      (∀ s ∈ Ioo (-δ) (1 + δ), HasDerivAt R_int (r s) s) := by
  let A : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s =>
    Matrix.of fun σ ν => if σ = 0 ∧ ν = 1 then r s else 0
  have hA_sm : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => A s σ ν) (Ioo a b) := by
    intro σ ν
    dsimp [A]
    by_cases h : σ = 0 ∧ ν = 1
    · simp only [h, and_self, ↓reduceIte]; exact hr
    · simp only [h, ↓reduceIte]; exact contDiffOn_const
  obtain ⟨δ, e, hδ_pos, ha_δ, hb_δ, he_sm, he_0, he_ode⟩ :=
    exists_linear_ode_on_open_cover_unit4 ha hb hA_sm (basisVec4 1)
  have he1_deriv : ∀ s ∈ Ioo (-δ) (1 + δ), HasDerivAt (fun u => e u 1) 0 s := by
    intro s hs
    refine (he_ode s hs 1).congr_deriv ?_
    dsimp [A]
    simp
  have he1_const : ∀ s ∈ Ioo (-δ) (1 + δ), e s 1 = 1 := by
    intro s hs
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
    have hsub : Icc (min 0 s) (max 0 s) ⊆ Ioo (-δ) (1 + δ) := by
      intro u hu
      exact ⟨lt_of_lt_of_le (lt_min h0_mem.1 hs.1) hu.1,
        lt_of_le_of_lt hu.2 (max_lt h0_mem.2 hs.2)⟩
    have hmvt := (convex_Icc (min 0 s) (max 0 s)).norm_image_sub_le_of_norm_deriv_le
      (C := 0)
      (fun u hu => (he1_deriv u (hsub hu)).differentiableAt)
      (fun u hu => by rw [(he1_deriv u (hsub hu)).deriv, norm_zero])
      ⟨min_le_left 0 s, le_max_left 0 s⟩
      ⟨min_le_right 0 s, le_max_right 0 s⟩
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmvt
    rw [hmvt, he_0, basisVec4_coord_ite]
    simp
  refine ⟨δ, fun s => e s 0, hδ_pos, ha_δ, hb_δ,
    (vec4CoordCLM 0).contDiff.comp_contDiffOn he_sm, ?_, ?_⟩
  · dsimp; rw [he_0, basisVec4_coord_ite]; simp
  · intro s hs
    refine (he_ode s hs 0).congr_deriv ?_
    dsimp [A]
    rw [Fin.sum_univ_four]
    simp [he1_const s hs]


namespace SmoothStationaryVacuumDOC4

variable (S : SmoothStationaryVacuumDOC4)

/-- Uniform causal competitor extractor from negative first- or second-order `u`-derivatives of
`twoParamEnergy4 S.g γ V W c₀ c₁ u s` at `u = 0` across `s ∈ [0, 1]`. -/
lemma exists_causalIn4_of_twoParamVar_neg_jet4
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {ε_adm : ℝ} (hε_adm : 0 < ε_adm)
    {γ V W c₀ c₁ : ℝ → Vec4}
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ₀) (1 + δ₀)))
    (hγ_maps : MapsTo γ (Ioo (-δ₀) (1 + δ₀)) S.exteriorDomain)
    (hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V (Ioo (-δ₀) (1 + δ₀)))
    (hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W (Ioo (-δ₀) (1 + δ₀)))
    (hc₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₀ (Ioo (-δ₀) δ₀))
    (hc₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) c₁ (Ioo (-δ₀) δ₀))
    (hc₀_0 : c₀ 0 = γ 0) (hc₁_0 : c₁ 0 = γ 1)
    (hγ_null : ∀ s ∈ Icc (0 : ℝ) 1, quadForm4 (S.g (γ s)) (deriv γ s) = 0)
    (hγ_fut : ∀ s ∈ Icc (0 : ℝ) 1, 0 < dirDeriv4 S.ϑ (γ s) (deriv γ s))
    (hneg :
      (∀ s ∈ Icc (0 : ℝ) 1,
        deriv (fun u => twoParamEnergy4 S.g γ V W c₀ c₁ u s) 0 < 0) ∨
      ((∀ s ∈ Icc (0 : ℝ) 1,
        deriv (fun u => twoParamEnergy4 S.g γ V W c₀ c₁ u s) 0 = 0) ∧
       (∀ s ∈ Icc (0 : ℝ) 1,
        deriv (deriv (fun u => twoParamEnergy4 S.g γ V W c₀ c₁ u s)) 0 < 0))) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < δ₀ ∧
      ∀ u ∈ Ioo (0 : ℝ) δ₁,
        ∃ c_adm : ℝ → Vec4,
          IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_adm ∧
          c_adm 0 = c₀ u ∧ c_adm 1 = c₁ u ∧
          (∀ s ∈ Icc (0 : ℝ) 1, dist (c_adm s) (γ s) < ε_adm) := by
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) S.exteriorDomain :=
    fun μ ν => S.vacuum.smooth μ ν
  obtain ⟨hΓ_cd, hT_cd, hE_cd_fn⟩ :=
    contDiffOn_twoParamVar4_and_energy hg_sm hγ_sm hV_sm hW_sm hc₀_sm hc₁_sm
  let U₀ : Set (ℝ × ℝ) := Ioo (-δ₀) δ₀ ×ˢ Ioo (-δ₀) (1 + δ₀)
  have hU₀_open : IsOpen U₀ := isOpen_Ioo.prod isOpen_Ioo
  have hdist_cont : ContinuousOn
      (fun p : ℝ × ℝ => dist (twoParamVar4 γ V W c₀ c₁ p.1 p.2) (γ p.2)) U₀ :=
    continuous_dist.comp_continuousOn
      (hΓ_cd.continuousOn.prodMk
        (hγ_sm.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
  let O_dom : Set (ℝ × ℝ) :=
    {p ∈ U₀ | twoParamVar4 γ V W c₀ c₁ p.1 p.2 ∈ S.exteriorDomain} ∩
      {p ∈ U₀ | dist (twoParamVar4 γ V W c₀ c₁ p.1 p.2) (γ p.2) < ε_adm}
  have hO_dom_open : IsOpen O_dom :=
    (hΓ_cd.continuousOn.isOpen_inter_preimage hU₀_open S.isOpen_exteriorDomain).inter
      (hdist_cont.isOpen_inter_preimage hU₀_open isOpen_Iio)
  have h0Icc_dom : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ O_dom := by
    rintro ⟨u, s⟩ ⟨hu, hs⟩
    have hu0 : u = 0 := hu
    subst hu0
    have hs_ioo : s ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h0s : ((0 : ℝ), s) ∈ U₀ := ⟨⟨by linarith, by linarith⟩, hs_ioo⟩
    refine ⟨⟨h0s, ?_⟩, ⟨h0s, ?_⟩⟩
    · rw [twoParamVar4_at_u_zero hc₀_0 hc₁_0 s]
      exact hγ_maps hs_ioo
    · rw [twoParamVar4_at_u_zero hc₀_0 hc₁_0 s, dist_self]
      exact hε_adm
  obtain ⟨δ_dom, hδ_dom_pos, hδ_dom_lt, htube_dom⟩ :=
    exists_thickened_tube_zero_prod_Icc hO_dom_open hδ₀ h0Icc_dom
  let U_dom : Set (ℝ × ℝ) := Ioo (-δ_dom) δ_dom ×ˢ Ioo (-δ_dom) (1 + δ_dom)
  have hU_dom_open : IsOpen U_dom := isOpen_Ioo.prod isOpen_Ioo
  have hU_dom_sub : U_dom ⊆ U₀ :=
    fun p hp => (htube_dom hp).1.1
  have hΓ_maps_dom : ∀ p ∈ U_dom, twoParamVar4 γ V W c₀ c₁ p.1 p.2 ∈ S.exteriorDomain :=
    fun p hp => (htube_dom hp).1.2
  have hE_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => twoParamEnergy4 S.g γ V W c₀ c₁ p.1 p.2) U_dom :=
    hE_cd_fn hδ_dom_pos hδ_dom_lt.le hΓ_maps_dom
  let E_pair : ℝ × ℝ → ℝ := fun p => twoParamEnergy4 S.g γ V W c₀ c₁ p.1 p.2
  let d1E_pair : ℝ × ℝ → ℝ := fun p => fderiv ℝ E_pair p ((1 : ℝ), (0 : ℝ))
  let d2E_pair : ℝ × ℝ → ℝ := fun p => fderiv ℝ d1E_pair p ((1 : ℝ), (0 : ℝ))
  have hd1E_cd : ContDiffOn ℝ (⊤ : ℕ∞) d1E_pair U_dom :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hE_cd.fderiv_of_isOpen hU_dom_open (m := (⊤ : ℕ∞)) (by simp))
  have hd2E_cd : ContDiffOn ℝ (⊤ : ℕ∞) d2E_pair U_dom :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hd1E_cd.fderiv_of_isOpen hU_dom_open (m := (⊤ : ℕ∞)) (by simp))
  have hd1E_eq : ∀ u s : ℝ, (u, s) ∈ U_dom →
      HasDerivAt (fun w => twoParamEnergy4 S.g γ V W c₀ c₁ w s) (d1E_pair (u, s)) u := by
    intro u s hus
    have hdiff : DifferentiableAt ℝ E_pair (u, s) :=
      contDiffOn_differentiableAt_qh hU_dom_open hE_cd hus
    have hcomp := (hdiff.hasFDerivAt.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u s)).hasDerivAt
    exact hcomp
  have hd2E_eq : ∀ u s : ℝ, (u, s) ∈ U_dom →
      HasDerivAt (deriv (fun w => twoParamEnergy4 S.g γ V W c₀ c₁ w s))
        (d2E_pair (u, s)) u := by
    intro u s hus
    have hs_ioo : s ∈ Ioo (-δ_dom) (1 + δ_dom) := hus.2
    have hev : deriv (fun w => twoParamEnergy4 S.g γ V W c₀ c₁ w s) =ᶠ[𝓝 u]
        (fun w => d1E_pair (w, s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hus.1] with w hw
      exact (hd1E_eq w s ⟨hw, hs_ioo⟩).deriv
    have hdiff : DifferentiableAt ℝ d1E_pair (u, s) :=
      contDiffOn_differentiableAt_qh hU_dom_open hd1E_cd hus
    have hd := (hdiff.hasFDerivAt.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u s)).hasDerivAt
    exact hd.congr_of_eventuallyEq hev
  -- Continuity of `dirDeriv4 S.ϑ (Γ p) (∂_s Γ p)` on `U_dom`
  let futFn : ℝ × ℝ → ℝ :=
    fun p => dirDeriv4 S.ϑ (twoParamVar4 γ V W c₀ c₁ p.1 p.2)
      (twoParamVel4 γ V W c₀ c₁ p.1 p.2)
  have hfut_cont : ContinuousOn futFn U_dom := by
    dsimp [futFn, dirDeriv4]
    refine continuousOn_finsetSum Finset.univ fun μ _ => ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ => twoParamVel4 γ V W c₀ c₁ p.1 p.2 μ) U_dom :=
      ((vec4CoordCLM μ).continuous.comp_continuousOn hT_cd.continuousOn).mono hU_dom_sub
    have hpϑ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ S.ϑ) S.exteriorDomain :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn
        (S.ϑ_smooth.fderiv_of_isOpen S.isOpen_exteriorDomain (m := (⊤ : ℕ∞)) (by simp))
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ => pderiv4 μ S.ϑ (twoParamVar4 γ V W c₀ c₁ p.1 p.2)) U_dom :=
      hpϑ_cd.continuousOn.comp (hΓ_cd.continuousOn.mono hU_dom_sub) hΓ_maps_dom
    exact h1.mul h2
  have h0Icc_fut : ∀ s ∈ Icc (0 : ℝ) 1, 0 < futFn (0, s) := by
    intro s hs
    dsimp [futFn]
    rw [twoParamVar4_at_u_zero hc₀_0 hc₁_0 s, twoParamVel4_at_u_zero hc₀_0 hc₁_0 s]
    exact hγ_fut s hs
  -- Build admissible C⁰-close future-causal piece once `twoParamEnergy4 ≤ 0` and `0 < futFn`
  have hmk_causal : ∀ u ∈ Ioo (0 : ℝ) δ_dom,
      (∀ s ∈ Icc (0 : ℝ) 1, twoParamEnergy4 S.g γ V W c₀ c₁ u s ≤ 0) →
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < futFn (u, s)) →
      ∃ c_adm : ℝ → Vec4,
        IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_adm ∧
        c_adm 0 = c₀ u ∧ c_adm 1 = c₁ u ∧
        (∀ s ∈ Icc (0 : ℝ) 1, dist (c_adm s) (γ s) < ε_adm) := by
    intro u hu hE_le hfut_pos
    have hu_dom : u ∈ Ioo (-δ_dom) δ_dom := ⟨by linarith [hu.1], hu.2⟩
    let c_u : ℝ → Vec4 := fun s => twoParamVar4 γ V W c₀ c₁ u s
    have hc_maps : MapsTo c_u (Icc (0 : ℝ) 1) S.exteriorDomain := by
      intro s hs
      exact hΓ_maps_dom (u, s) ⟨hu_dom, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have hc_sm : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) c_u s := by
      intro s hs
      have hsub_cd : ContDiffOn ℝ (⊤ : ℕ∞) c_u (Ioo (-δ₀) (1 + δ₀)) :=
        (hΓ_cd.comp ((contDiff_const (c := u)).prodMk contDiff_id).contDiffOn
          (fun τ hτ => ⟨⟨by linarith [hu_dom.1], by linarith [hu_dom.2]⟩, hτ⟩)).congr
          (fun _ _ => by simp [c_u, Function.comp])
      exact hsub_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hc_deriv : ∀ s ∈ Icc (0 : ℝ) 1, deriv c_u s = twoParamVel4 γ V W c₀ c₁ u s := by
      intro s hs
      have hs_ioo : s ∈ Ioo (-δ₀) (1 + δ₀) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hasDerivAt_twoParamVar4_s (c₀ := c₀) (c₁ := c₁) (u := u)
        (contDiffOn_differentiableAt_qh isOpen_Ioo hγ_sm hs_ioo)
        (contDiffOn_differentiableAt_qh isOpen_Ioo hV_sm hs_ioo)
        (contDiffOn_differentiableAt_qh isOpen_Ioo hW_sm hs_ioo)).deriv
    have hpiece : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_u := by
      refine ⟨zero_lt_one, hc_maps, hc_sm, ?_⟩
      intro s hs
      rw [hc_deriv s hs]
      exact ⟨hE_le s hs, hfut_pos s hs⟩
    have hc0_eq : c_u 0 = c₀ u := twoParamVar4_at_s_zero γ V W c₀ c₁ u
    have hc1_eq : c_u 1 = c₁ u := twoParamVar4_at_s_one γ V W c₀ c₁ u
    refine ⟨c_u, hpiece, hc0_eq, hc1_eq, fun s hs => ?_⟩
    exact (htube_dom (a := (u, s)) ⟨hu_dom, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩).2.2
  rcases hneg with hd1_neg | ⟨hd1_zero, hd2_neg⟩
  · let O_neg1 : Set (ℝ × ℝ) :=
      {p ∈ U_dom | 0 < futFn p} ∩ {p ∈ U_dom | d1E_pair p < 0}
    have hO_neg1_open : IsOpen O_neg1 :=
      (hfut_cont.isOpen_inter_preimage hU_dom_open isOpen_Ioi).inter
        (hd1E_cd.continuousOn.isOpen_inter_preimage hU_dom_open isOpen_Iio)
    have h0Icc_neg1 : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ O_neg1 := by
      rintro ⟨u, s⟩ ⟨hu, hs⟩
      have hu0 : u = 0 := hu
      subst hu0
      have h0s : ((0 : ℝ), s) ∈ U_dom :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      refine ⟨⟨h0s, h0Icc_fut s hs⟩, ⟨h0s, ?_⟩⟩
      rw [← (hd1E_eq 0 s h0s).deriv]
      exact hd1_neg s hs
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, htube1⟩ :=
      exists_thickened_tube_zero_prod_Icc hO_neg1_open hδ_dom_pos h0Icc_neg1
    refine ⟨δ₁, hδ₁_pos, lt_trans hδ₁_lt hδ_dom_lt, ?_⟩
    intro u hu
    refine hmk_causal u ⟨hu.1, lt_trans hu.2 hδ₁_lt⟩ (fun s hs => ?_) (fun s hs => ?_)
    · have hs_ioo : s ∈ Ioo (-δ₁) (1 + δ₁) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hanti : StrictAntiOn (fun w => twoParamEnergy4 S.g γ V W c₀ c₁ w s) (Icc 0 u) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 u)
          (fun w hw => (hd1E_eq w s
            (htube1 (a := (w, s)) ⟨⟨by linarith [hw.1, hδ₁_pos], lt_of_le_of_lt hw.2 hu.2⟩, hs_ioo⟩).1.1).continuousAt.continuousWithinAt)
          ?_
        intro w hw
        rw [interior_Icc] at hw
        have hw_mem := htube1 (a := (w, s)) ⟨⟨by linarith [hw.1, hδ₁_pos], lt_trans hw.2 hu.2⟩, hs_ioo⟩
        rw [(hd1E_eq w s hw_mem.1.1).deriv]
        exact hw_mem.2.2
      have hlt : twoParamEnergy4 S.g γ V W c₀ c₁ u s <
          twoParamEnergy4 S.g γ V W c₀ c₁ 0 s :=
        hanti ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩ hu.1
      have hE0 : twoParamEnergy4 S.g γ V W c₀ c₁ 0 s = 0 := by
        unfold twoParamEnergy4
        rw [twoParamVar4_at_u_zero hc₀_0 hc₁_0 s, twoParamVel4_at_u_zero hc₀_0 hc₁_0 s]
        exact hγ_null s hs
      linarith
    · exact (htube1 ⟨⟨by linarith [hu.1], hu.2⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩).1.2
  · let O_neg2 : Set (ℝ × ℝ) :=
      {p ∈ U_dom | 0 < futFn p} ∩ {p ∈ U_dom | d2E_pair p < 0}
    have hO_neg2_open : IsOpen O_neg2 :=
      (hfut_cont.isOpen_inter_preimage hU_dom_open isOpen_Ioi).inter
        (hd2E_cd.continuousOn.isOpen_inter_preimage hU_dom_open isOpen_Iio)
    have h0Icc_neg2 : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ O_neg2 := by
      rintro ⟨u, s⟩ ⟨hu, hs⟩
      have hu0 : u = 0 := hu
      subst hu0
      have h0s : ((0 : ℝ), s) ∈ U_dom :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      refine ⟨⟨h0s, h0Icc_fut s hs⟩, ⟨h0s, ?_⟩⟩
      rw [← (hd2E_eq 0 s h0s).deriv]
      exact hd2_neg s hs
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, htube2⟩ :=
      exists_thickened_tube_zero_prod_Icc hO_neg2_open hδ_dom_pos h0Icc_neg2
    refine ⟨δ₁, hδ₁_pos, lt_trans hδ₁_lt hδ_dom_lt, ?_⟩
    intro u hu
    refine hmk_causal u ⟨hu.1, lt_trans hu.2 hδ₁_lt⟩ (fun s hs => ?_) (fun s hs => ?_)
    · have hs_ioo : s ∈ Ioo (-δ₁) (1 + δ₁) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd1_anti : StrictAntiOn
          (deriv (fun w => twoParamEnergy4 S.g γ V W c₀ c₁ w s)) (Icc 0 u) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 u)
          (fun w hw => (hd2E_eq w s
            (htube2 (a := (w, s)) ⟨⟨by linarith [hw.1, hδ₁_pos], lt_of_le_of_lt hw.2 hu.2⟩, hs_ioo⟩).1.1).continuousAt.continuousWithinAt)
          ?_
        intro w hw
        rw [interior_Icc] at hw
        have hw_mem := htube2 (a := (w, s)) ⟨⟨by linarith [hw.1, hδ₁_pos], lt_trans hw.2 hu.2⟩, hs_ioo⟩
        rw [(hd2E_eq w s hw_mem.1.1).deriv]
        exact hw_mem.2.2
      have hE_anti : StrictAntiOn
          (fun w => twoParamEnergy4 S.g γ V W c₀ c₁ w s) (Icc 0 u) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 u)
          (fun w hw => (hd1E_eq w s
            (htube2 (a := (w, s)) ⟨⟨by linarith [hw.1, hδ₁_pos], lt_of_le_of_lt hw.2 hu.2⟩, hs_ioo⟩).1.1).continuousAt.continuousWithinAt)
          ?_
        intro w hw
        rw [interior_Icc] at hw
        have hd1_lt : deriv (fun τ => twoParamEnergy4 S.g γ V W c₀ c₁ τ s) w <
            deriv (fun τ => twoParamEnergy4 S.g γ V W c₀ c₁ τ s) 0 :=
          hd1_anti ⟨le_rfl, hu.1.le⟩ ⟨hw.1.le, hw.2.le⟩ hw.1
        rwa [hd1_zero s hs] at hd1_lt
      have hlt : twoParamEnergy4 S.g γ V W c₀ c₁ u s <
          twoParamEnergy4 S.g γ V W c₀ c₁ 0 s :=
        hE_anti ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩ hu.1
      have hE0 : twoParamEnergy4 S.g γ V W c₀ c₁ 0 s = 0 := by
        unfold twoParamEnergy4
        rw [twoParamVar4_at_u_zero hc₀_0 hc₁_0 s, twoParamVel4_at_u_zero hc₀_0 hc₁_0 s]
        exact hγ_null s hs
      linarith
    · exact (htube2 ⟨⟨by linarith [hu.1], hu.2⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩).1.2

/-- At any `x ∈ S.exteriorDomain`, any future-directed timelike vector `T₀` and future-directed
causal vector `L` satisfy `bilinForm4 (S.g x) T₀ L < 0`. -/
lemma causal_pair_neg_of_dirDeriv4_temporal_pos {x : Vec4} (hx : x ∈ S.exteriorDomain)
    {T₀ L : Vec4} (hT₀_tl : quadForm4 (S.g x) T₀ < 0) (hT₀_fut : 0 < dirDeriv4 S.ϑ x T₀)
    (hL_caus : quadForm4 (S.g x) L ≤ 0) (hL_fut : 0 < dirDeriv4 S.ϑ x L) :
    bilinForm4 (S.g x) T₀ L < 0 := by
  have hE := S.isOpen_exteriorDomain
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S.g y μ ν) S.exteriorDomain :=
    fun μ ν => S.vacuum.smooth μ ν
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun y hy => S.vacuum.lorentzian y hy
  let G := coreLorentzianMetric4 hE hg_sm hg_lor
  let T_or := coreTimeOrientation4 hE hg_sm hg_lor S.ϑ_smooth S.ϑ_timelike_gradient
  let xU : OpenSpacetime4 S.exteriorDomain hE := ⟨x, hx⟩
  obtain ⟨hL_fc, hL_ne⟩ :=
    (futureCausalAt_iff_quad_and_dirDeriv hE hg_sm hg_lor S.ϑ_smooth
      S.ϑ_timelike_gradient xU L).mpr ⟨hL_caus, hL_fut⟩
  have hT_form_tl : G.form xU T₀ T₀ < 0 := by
    change matrixBilinCLM4 (S.g x) T₀ T₀ < 0
    rw [matrixBilinCLM4_apply]; exact hT₀_tl
  have hT_orient : G.form xU (T_or.field xU) T₀ < 0 := by
    change matrixBilinCLM4 (S.g x) (-lorentzGrad4 S.g S.ϑ x) T₀ < 0
    rw [matrixBilinCLM4_apply, bilinForm4_neg_left,
        bilinForm4_lorentzGrad4_eq_dirDeriv4 (hg_lor x hx) T₀]
    linarith
  have hlt := G.pair_neg_of_future (T_or.timelike xU) hT_form_tl hT_orient hL_fc hL_ne
  change matrixBilinCLM4 (S.g x) T₀ L < 0 at hlt
  rwa [matrixBilinCLM4_apply] at hlt

/-- In the asymptotic end `R / 2 < ‖spatialProj4 z‖` (`R ≥ S.asympRadius`), any future-directed
null vector `L = d(S.endMap4)_z(v)` (`quadForm4 (S.g x) L = 0`, `0 < dirDeriv4 S.ϑ x L`) pulls back
to a `S.g_end`-null vector `v` with `0 < v 0` and negative stationary Killing pairing
`bilinForm4 (S.g_end z) (basisVec4 0) v = bilinForm4 (S.g x) (basisVec4 0) L < 0`. -/
lemma g_end_future_null_vel_zero_pos
    {R : ℝ} (hR : S.asympRadius ≤ R) {z : Vec4}
    (hz : R / 2 < ‖spatialProj4 z‖) {v : Vec4}
    (hnull : quadForm4 (S.g (S.endMap4 z)) (fderiv ℝ S.endMap4 z v) = 0)
    (hfut : 0 < dirDeriv4 S.ϑ (S.endMap4 z) (fderiv ℝ S.endMap4 z v)) :
    0 < v 0 ∧
    quadForm4 (S.g_end z) v = 0 ∧
    bilinForm4 (S.g_end z) (basisVec4 0) v =
      bilinForm4 (S.g (S.endMap4 z)) (basisVec4 0) (fderiv ℝ S.endMap4 z v) ∧
    bilinForm4 (S.g (S.endMap4 z)) (basisVec4 0) (fderiv ℝ S.endMap4 z v) < 0 := by
  obtain ⟨hz_end, hclose, _, _⟩ := S.g_end_far_bounds hR hz
  have hU_end_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hEnd_d : DifferentiableAt ℝ S.endMap4 z :=
    contDiffOn_differentiableAt_qh hU_end_open S.contDiffOn_endMap4 hz_end
  let x : Vec4 := S.endMap4 z
  have hx : x ∈ S.exteriorDomain := S.endMap4_maps_exterior hz_end
  let L : Vec4 := fderiv ℝ S.endMap4 z v
  have hnull_end : quadForm4 (S.g_end z) v = 0 := by
    unfold quadForm4
    dsimp [g_end]
    rw [pullbackSym2_4_bilinForm4_eq hEnd_d v v]
    exact hnull
  have hfderiv_e0 : fderiv ℝ S.endMap4 z (basisVec4 0) = basisVec4 0 := by
    have hfl : ∀ s : ℝ, S.endMap4 (z + s • basisVec4 0) = x + s • basisVec4 0 := by
      intro s
      have h1 : z + s • basisVec4 0 = stationaryFlow4 s z := by
        ext μ; rfl
      have h2 : x + s • basisVec4 0 = stationaryFlow4 s x := by
        ext μ; rfl
      rw [h1, h2, S.endMap4_stationaryFlow s z]
    have hd1 : HasDerivAt (fun s : ℝ => z + s • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add z
    have hd2 : HasDerivAt (fun s : ℝ => x + s • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x
    have hcomp : HasDerivAt (fun s : ℝ => S.endMap4 (z + s • basisVec4 0))
        (fderiv ℝ S.endMap4 z (basisVec4 0)) 0 := by
      have hz0 : z + (0 : ℝ) • basisVec4 0 = z := by simp
      have hEnd0 : HasFDerivAt S.endMap4 (fderiv ℝ S.endMap4 z) (z + (0 : ℝ) • basisVec4 0) := by
        rw [hz0]; exact hEnd_d.hasFDerivAt
      exact hEnd0.comp_hasDerivAt 0 hd1
    have hcomp' : HasDerivAt (fun s : ℝ => x + s • basisVec4 0)
        (fderiv ℝ S.endMap4 z (basisVec4 0)) 0 := by
      simpa [hfl] using hcomp
    exact hcomp'.unique hd2
  have hpair_eq :
      bilinForm4 (S.g_end z) (basisVec4 0) v =
        bilinForm4 (S.g x) (basisVec4 0) L := by
    dsimp [g_end, x, L]
    rw [pullbackSym2_4_bilinForm4_eq hEnd_d (basisVec4 0) v, hfderiv_e0]
  have hT_tl : quadForm4 (S.g x) (basisVec4 0) < 0 := by
    have hq_eq : quadForm4 (S.g_end z) (basisVec4 0) = quadForm4 (S.g x) (basisVec4 0) := by
      unfold quadForm4
      dsimp [g_end, x]
      rw [pullbackSym2_4_bilinForm4_eq hEnd_d (basisVec4 0) (basisVec4 0), hfderiv_e0]
    have hq_end : quadForm4 (S.g_end z) (basisVec4 0) = S.g_end z 0 0 := by
      unfold quadForm4 bilinForm4
      simp [basisVec4_coord_ite]
    have h00 := hclose 0 0
    have hη00 : minkowskiMat4 0 0 = -1 := rfl
    rw [hη00] at h00
    linarith [(abs_le.mp h00).2]
  have hT_fut : 0 < dirDeriv4 S.ϑ x (basisVec4 0) := by
    have hkill := S.ϑ_stationary_rate x hx
    have heq_T : dirDeriv4 S.ϑ x (basisVec4 0) = dirDeriv4 S.ϑ x (stationaryVec4 x) := rfl
    rw [heq_T, hkill]
    exact zero_lt_one
  have hpair_neg : bilinForm4 (S.g x) (basisVec4 0) L < 0 :=
    S.causal_pair_neg_of_dirDeriv4_temporal_pos hx hT_tl hT_fut hnull.le hfut
  have hv0_pos : 0 < v 0 := by
    by_contra hnot
    have hv0_le : v 0 ≤ 0 := le_of_not_gt hnot
    rcases lt_or_eq_of_le hv0_le with hv0_lt | hv0_eq
    · have hneg0 : 0 < (-v) 0 := by change 0 < -(v 0); linarith
      have hnull_neg : quadForm4 (S.g_end z) (-v) = 0 := by
        have heq : quadForm4 (S.g_end z) (-v) = quadForm4 (S.g_end z) v := by
          unfold quadForm4 bilinForm4
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          change S.g_end z μ ν * -(v μ) * -(v ν) = S.g_end z μ ν * v μ * v ν; ring
        rw [heq]; exact hnull_end
      obtain ⟨_, _, _, hlo_neg, _⟩ :=
        S.g_end_null_vel_and_energy_bounds hR hz hneg0 hnull_neg
      have hbilin_neg :
          bilinForm4 (S.g_end z) (basisVec4 0) (-v) =
            -bilinForm4 (S.g_end z) (basisVec4 0) v := by
        unfold bilinForm4
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun μ _ => by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ν _ => by
            change S.g_end z μ ν * (basisVec4 0 : Vec4) μ * -(v ν) =
              -(S.g_end z μ ν * (basisVec4 0 : Vec4) μ * v ν); ring
      rw [hbilin_neg, neg_neg, hpair_eq] at hlo_neg
      linarith
    · let u : Vec3 := spatialProj4 v
      have hu_sq : ∑ i : Fin 3, (v i.succ) ^ 2 = ‖u‖ ^ 2 := by
        simpa [u, spatialProj4] using vec3_sum_coord_sq u
      have hv_abs : ∀ i : Fin 3, |v i.succ| ≤ ‖u‖ := fun i => by
        simpa [u, spatialProj4] using vec3_abs_coord_le_norm u i
      have hsum_v : ∑ μ : Fin 4, |v μ| ≤ 3 * ‖u‖ := by
        rw [Fin.sum_univ_four, hv0_eq, abs_zero, zero_add]
        have h1 : |v 1| ≤ ‖u‖ := hv_abs 0
        have h2 : |v 2| ≤ ‖u‖ := hv_abs 1
        have h3 : |v 3| ≤ ‖u‖ := hv_abs 2
        linarith
      have hη_quad : quadForm4 minkowskiMat4 v = ‖u‖ ^ 2 := by
        unfold quadForm4 bilinForm4
        simp only [minkowskiMat4, Matrix.diagonal_apply, Fin.sum_univ_four,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ↓reduceIte, hv0_eq]
        have h3 : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 = ‖u‖ ^ 2 := by
          simpa [Fin.sum_univ_three] using hu_sq
        linarith
      have hdiff_q : |quadForm4 (S.g_end z) v - quadForm4 minkowskiMat4 v| ≤
          (1 / 2000 : ℝ) * (∑ μ : Fin 4, |v μ|) ^ 2 := by
        simpa only [quadForm4, sq, mul_assoc] using
          bilinForm4_close_minkowski_diff_qh hclose v v
      rw [hnull_end, hη_quad, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg ‖u‖)] at hdiff_q
      have hsq_le : (∑ μ : Fin 4, |v μ|) ^ 2 ≤ 9 * ‖u‖ ^ 2 := by
        nlinarith [hsum_v, norm_nonneg u, Finset.sum_nonneg (fun μ (_ : μ ∈ Finset.univ) => abs_nonneg (v μ))]
      have hu_zero : ‖u‖ = 0 := by
        have : ‖u‖ ^ 2 ≤ 0 := by linarith
        exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
      have hv_zero : v = 0 := by
        ext μ
        cases μ using Fin.cases with
        | zero => exact hv0_eq
        | succ i =>
          have hle := hv_abs i
          rw [hu_zero, abs_nonpos_iff] at hle
          exact hle
      have hL_zero : L = 0 := by dsimp [L]; rw [hv_zero, map_zero]
      have hpair0 : bilinForm4 (S.g x) (basisVec4 0) L = 0 := by
        rw [hL_zero]; unfold bilinForm4; simp
      linarith
  exact ⟨hv0_pos, hnull_end, hpair_eq, hpair_neg⟩

lemma isCompact_Φ_end_closedShell3 {r₁ r₂ : ℝ} (hr₁ : S.R_end < r₁) :
    IsCompact (S.Φ_end '' {y : Vec3 | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ r₂}) :=
  (isCompact_closedShell3_e3 r₁ r₂).image_of_continuousOn
    (S.Φ_end_smooth.continuousOn.mono fun _ hy => lt_of_lt_of_le hr₁ hy.1)


/-- Every future-directed null geodesic `γ : (-δ_γ, 1 + δ_γ) → S.exteriorDomain` joining
`S.endMap4 (t₁, y₁)` (`‖y₁‖ = R ≥ S.asympRadius`) at `s = 0` to `S.endMap4 (t₂, y₂)` (`‖y₂‖ = R`)
at `s = 1` pulls back at its endpoints to `S.g_end`-null velocities `v₀_end, v₁_end` satisfying
`⟪y₁, spatialProj4 v₀_end⟫ < 0` (strictly inward at `s = 0`) and `0 < ⟪y₂, spatialProj4 v₁_end⟫`
(strictly outward at `s = 1`). -/
lemma sphere_geodesic_radial_in_out_signs
    {R : ℝ} (hR : S.asympRadius ≤ R)
    {δ_γ : ℝ} (hδ_γ : 0 < δ_γ)
    {γ : ℝ → Vec4}
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ_γ) (1 + δ_γ)))
    (hγ_maps : MapsTo γ (Ioo (-δ_γ) (1 + δ_γ)) S.exteriorDomain)
    (hγ_geod : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ),
      covAccelVec4 S.g (γ s) (deriv γ s) (deriv (deriv γ) s) = 0)
    (hγ_null : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ), quadForm4 (S.g (γ s)) (deriv γ s) = 0)
    (hγ_fut : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ), 0 < dirDeriv4 S.ϑ (γ s) (deriv γ s))
    {t₁ t₂ : ℝ} {y₁ y₂ : Vec3} (hy₁ : ‖y₁‖ = R) (hy₂ : ‖y₂‖ = R)
    (hγ0 : γ 0 = S.endMap4 (spacetimePoint4 t₁ y₁))
    (hγ1 : γ 1 = S.endMap4 (spacetimePoint4 t₂ y₂)) :
    ∃ v₀_end v₁_end : Vec4,
      fderiv ℝ S.endMap4 (spacetimePoint4 t₁ y₁) v₀_end = deriv γ 0 ∧
      0 < v₀_end 0 ∧
      quadForm4 (S.g_end (spacetimePoint4 t₁ y₁)) v₀_end = 0 ∧
      @inner ℝ Vec3 _ y₁ (spatialProj4 v₀_end) < 0 ∧
      fderiv ℝ S.endMap4 (spacetimePoint4 t₂ y₂) v₁_end = deriv γ 1 ∧
      0 < v₁_end 0 ∧
      quadForm4 (S.g_end (spacetimePoint4 t₂ y₂)) v₁_end = 0 ∧
      0 < @inner ℝ Vec3 _ y₂ (spatialProj4 v₁_end) := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hR_gt_end : S.R_end < R := lt_of_lt_of_le S.asympRadius_gt_R_end hR
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) S.exteriorDomain :=
    fun μ ν => S.vacuum.smooth μ ν
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun x hx => S.vacuum.lorentzian x hx
  have hU_end_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hQ_end_cyl_open : IsOpen (stationaryCylinder4 S.Q_end) :=
    isOpen_stationaryCylinder4_e4 S.Q_end_open
  let O_end : Set ℝ :=
    {s ∈ Ioo (-δ_γ) (1 + δ_γ) | γ s ∈ stationaryCylinder4 S.Q_end}
  have hO_end_open : IsOpen O_end :=
    hγ_sm.continuousOn.isOpen_inter_preimage isOpen_Ioo hQ_end_cyl_open
  obtain ⟨z, hz_def⟩ : ∃ z_fn : ℝ → Vec4, z_fn = fun s => S.endMap4Inv (γ s) := ⟨_, rfl⟩
  have hz_apply : ∀ s : ℝ, z s = S.endMap4Inv (γ s) := fun s => congrFun hz_def s
  have hz_sm : ContDiffOn ℝ (⊤ : ℕ∞) z O_end := by
    rw [hz_def]
    exact S.contDiffOn_endMap4Inv.comp (hγ_sm.mono (fun _ h => h.1)) (fun _ h => h.2)
  have hz_end_mem : ∀ s ∈ O_end, z s ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    intro s hs; rw [hz_apply s]; exact S.endMap4Inv_maps hs.2
  have hz_right : ∀ s ∈ O_end, S.endMap4 (z s) = γ s := by
    intro s hs; rw [hz_apply s]; exact S.endMap4_right_inv hs.2
  have hz_fderiv : ∀ s ∈ O_end, fderiv ℝ S.endMap4 (z s) (deriv z s) = deriv γ s := by
    intro s hs
    have hEnd_d : DifferentiableAt ℝ S.endMap4 (z s) :=
      contDiffOn_differentiableAt_qh hU_end_open S.contDiffOn_endMap4 (hz_end_mem s hs)
    have hz_d : HasDerivAt z (deriv z s) s :=
      (contDiffOn_differentiableAt_qh hO_end_open hz_sm hs).hasDerivAt
    have hγ_d : HasDerivAt γ (deriv γ s) s :=
      (contDiffOn_differentiableAt_qh isOpen_Ioo hγ_sm hs.1).hasDerivAt
    have hcomp : HasDerivAt (fun u => S.endMap4 (z u)) (fderiv ℝ S.endMap4 (z s) (deriv z s)) s :=
      hEnd_d.hasFDerivAt.comp_hasDerivAt s hz_d
    have hev : (fun u => S.endMap4 (z u)) =ᶠ[𝓝 s] γ := by
      filter_upwards [hO_end_open.mem_nhds hs] with u hu
      exact hz_right u hu
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique hγ_d
  have hz_geod : ∀ s ∈ O_end,
      covAccelVec4 S.g_end (z s) (deriv z s) (deriv (deriv z) s) = 0 := by
    intro s hs
    have hdet := S.g_end_det_ne_zero (hz_end_mem s hs)
    refine bilinForm4_nondegenerate_of_det_ne_zero hdet (ContinuousLinearMap.ext fun w => ?_)
    rw [matrixBilinCLM4_apply, map_zero]
    have hpb := pullback_covAccel_pair_eq4 S.isOpen_exteriorDomain hU_end_open
      S.contDiffOn_endMap4 S.endMap4_maps_exterior hg_sm hg_lor
      (hz_sm.contDiffAt (hO_end_open.mem_nhds hs)) (hz_end_mem s hs)
      (S.jacobianMat4_endMap4_det_ne_zero (hz_end_mem s hs)) w
    dsimp only at hpb
    have hev : (S.endMap4 ∘ z) =ᶠ[𝓝 s] γ := by
      filter_upwards [hO_end_open.mem_nhds hs] with u hu
      exact hz_right u hu
    have hev_d1 : deriv (S.endMap4 ∘ z) =ᶠ[𝓝 s] deriv γ := hev.deriv
    have hd1 : deriv (S.endMap4 ∘ z) s = deriv γ s := hev_d1.self_of_nhds
    have hd2 : deriv (deriv (S.endMap4 ∘ z)) s = deriv (deriv γ) s := hev_d1.deriv_eq
    have hc0 : (S.endMap4 ∘ z) s = γ s := hz_right s hs
    change bilinForm4 (S.g_end (z s)) (covAccelVec4 S.g_end (z s) (deriv z s) (deriv (deriv z) s)) w = 0
    dsimp [g_end]
    rw [hpb, hc0, hd1, hd2, hγ_geod s hs.1]
    unfold bilinForm4; simp
  -- Constant Killing energy along `γ`
  have hE_const : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ),
      bilinForm4 (S.g (γ s)) (basisVec4 0) (deriv γ s) =
        bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0) := by
    intro s hs
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ_γ) (1 + δ_γ) := ⟨by linarith, by linarith⟩
    let E_fn : ℝ → ℝ := fun u => bilinForm4 (S.g (γ u)) (deriv γ u) (basisVec4 0)
    have hEd : ∀ u ∈ Ioo (-δ_γ) (1 + δ_γ), HasDerivAt E_fn 0 u := fun u hu =>
      S.hasDerivAt_killing_energy_zero_along_geodesic
        (hγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hu)) (hγ_maps hu) (hγ_geod u hu)
    have hsub : Icc (min 0 s) (max 0 s) ⊆ Ioo (-δ_γ) (1 + δ_γ) := fun u hu =>
      ⟨lt_of_lt_of_le (lt_min h0_mem.1 hs.1) hu.1,
        lt_of_le_of_lt hu.2 (max_lt h0_mem.2 hs.2)⟩
    have hmvt := (convex_Icc (min 0 s) (max 0 s)).norm_image_sub_le_of_norm_deriv_le
      (C := 0)
      (fun u hu => (hEd u (hsub hu)).differentiableAt)
      (fun u hu => by rw [(hEd u (hsub hu)).deriv, norm_zero])
      ⟨min_le_left 0 s, le_max_left 0 s⟩
      ⟨min_le_right 0 s, le_max_right 0 s⟩
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmvt
    have hsym_s := bilinForm4_symm_of_isSymm (hg_lor (γ s) (hγ_maps hs)).isSymm
      (basisVec4 0) (deriv γ s)
    have hsym_0 := bilinForm4_symm_of_isSymm (hg_lor (γ 0) (hγ_maps h0_mem)).isSymm
      (basisVec4 0) (deriv γ 0)
    rw [hsym_s, hsym_0]
    exact hmvt
  -- Endpoint properties at `s = 0` and `s = 1`
  let z₀_pt : Vec4 := spacetimePoint4 t₁ y₁
  let z₁_pt : Vec4 := spacetimePoint4 t₂ y₂
  have hz₀_end : z₀_pt ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change S.R_end < ‖spatialProj4 z₀_pt‖
    rw [spatialProj4_spacetimePoint4_e4, hy₁]; exact hR_gt_end
  have hz₁_end : z₁_pt ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change S.R_end < ‖spatialProj4 z₁_pt‖
    rw [spatialProj4_spacetimePoint4_e4, hy₂]; exact hR_gt_end
  have h0_O : (0 : ℝ) ∈ O_end := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [hγ0]; exact S.endMap4_maps hz₀_end
  have h1_O : (1 : ℝ) ∈ O_end := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [hγ1]; exact S.endMap4_maps hz₁_end
  have hz0_eq : z 0 = z₀_pt := by
    rw [hz_apply 0, hγ0]; exact S.endMap4_left_inv hz₀_end
  have hz1_eq : z 1 = z₁_pt := by
    rw [hz_apply 1, hγ1]; exact S.endMap4_left_inv hz₁_end
  have hfar_props : ∀ s ∈ O_end, R / 2 < ‖spatialProj4 (z s)‖ →
      0 < deriv z s 0 ∧
      quadForm4 (S.g_end (z s)) (deriv z s) = 0 ∧
      ‖spatialProj4 (deriv z s)‖ ≤
        2 * (-bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0)) := by
    intro s hs hrad
    have hnull_s : quadForm4 (S.g (S.endMap4 (z s))) (fderiv ℝ S.endMap4 (z s) (deriv z s)) = 0 := by
      rw [hz_right s hs, hz_fderiv s hs]; exact hγ_null s hs.1
    have hfut_s : 0 < dirDeriv4 S.ϑ (S.endMap4 (z s)) (fderiv ℝ S.endMap4 (z s) (deriv z s)) := by
      rw [hz_right s hs, hz_fderiv s hs]; exact hγ_fut s hs.1
    obtain ⟨hv0_pos, hnull_end, hpair_eq, _⟩ :=
      S.g_end_future_null_vel_zero_pos hR hrad hnull_s hfut_s
    obtain ⟨_, hsp_hi, _, hE_lo, _⟩ :=
      S.g_end_null_vel_and_energy_bounds hR hrad hv0_pos hnull_end
    rw [hpair_eq, hz_right s hs, hz_fderiv s hs, hE_const s hs.1] at hE_lo
    let E_T : ℝ := -bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0)
    have hE_T_pos : 0 < E_T := by dsimp [E_T]; linarith
    have hv0_le : deriv z s 0 ≤ (100 / 98 : ℝ) * E_T := by dsimp [E_T] at hE_lo ⊢; linarith
    have hsp_sq_le : ‖spatialProj4 (deriv z s)‖ ^ 2 ≤ (2 * E_T) ^ 2 := by
      have hv0_sq : (deriv z s 0) ^ 2 ≤ ((100 / 98 : ℝ) * E_T) ^ 2 :=
        sq_le_sq' (by linarith) hv0_le
      nlinarith
    have hsp_le : ‖spatialProj4 (deriv z s)‖ ≤ 2 * E_T := by
      nlinarith [norm_nonneg (spatialProj4 (deriv z s)), hE_T_pos]
    exact ⟨hv0_pos, hnull_end, hsp_le⟩
  have hz₀_half : R / 2 < ‖spatialProj4 (z 0)‖ := by
    rw [hz0_eq]; dsimp [z₀_pt]; rw [spatialProj4_spacetimePoint4_e4, hy₁]; linarith
  have hz₁_half : R / 2 < ‖spatialProj4 (z 1)‖ := by
    rw [hz1_eq]; dsimp [z₁_pt]; rw [spatialProj4_spacetimePoint4_e4, hy₂]; linarith
  obtain ⟨hv0_pos0, hnull0, _⟩ := hfar_props 0 h0_O hz₀_half
  obtain ⟨hv0_pos1, hnull1, _⟩ := hfar_props 1 h1_O hz₁_half
  obtain ⟨C_vel, hC_vel_def⟩ :
      ∃ C : ℝ, C = 2 * (-bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0)) := ⟨_, rfl⟩
  have hC_vel_pos : 0 < C_vel := by
    obtain ⟨_, _, _, hneg0⟩ := S.g_end_future_null_vel_zero_pos hR hz₀_half
      (by rw [hz_right 0 h0_O, hz_fderiv 0 h0_O]; exact hγ_null 0 h0_O.1)
      (by rw [hz_right 0 h0_O, hz_fderiv 0 h0_O]; exact hγ_fut 0 h0_O.1)
    rw [hz_right 0 h0_O, hz_fderiv 0 h0_O] at hneg0
    rw [hC_vel_def]; linarith
  -- Smooth squared radius function `f_r(s) = ∑_i (z s i.succ)^2 = ‖spatialProj4 (z s)‖^2`
  obtain ⟨f_r, hf_r_def⟩ : ∃ fr : ℝ → ℝ, fr = fun s => ‖spatialProj4 (z s)‖ ^ 2 := ⟨_, rfl⟩
  have hf_r_apply : ∀ s : ℝ, f_r s = ‖spatialProj4 (z s)‖ ^ 2 := fun s => congrFun hf_r_def s
  have hf_r_eq_sum : ∀ s : ℝ, f_r s = ∑ i : Fin 3, (z s i.succ) ^ 2 := by
    intro s
    rw [hf_r_apply s]
    have h1 := (vec3_sum_coord_sq (spatialProj4 (z s))).symm
    simpa [spatialProj4] using h1
  have hf_r_sm : ContDiffOn ℝ (⊤ : ℕ∞) f_r O_end := by
    refine (ContDiffOn.sum fun i _ => ?_).congr (fun s _ => hf_r_eq_sum s)
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => z s i.succ) O_end :=
      (vec4CoordCLM i.succ).contDiff.comp_contDiffOn hz_sm
    simpa [sq] using hc.mul hc
  have hdf_r_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f_r) O_end :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (hf_r_sm.fderiv_of_isOpen hO_end_open (m := (⊤ : ℕ∞)) (by simp))).congr (fun _ _ => rfl)
  have hddf_r_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv f_r)) O_end :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (hdf_r_sm.fderiv_of_isOpen hO_end_open (m := (⊤ : ℕ∞)) (by simp))).congr (fun _ _ => rfl)
  have hf_r_conv : ∀ s ∈ O_end, 3 * R / 4 ≤ ‖spatialProj4 (z s)‖ →
      HasDerivAt f_r (2 * @inner ℝ Vec3 _ (spatialProj4 (z s)) (spatialProj4 (deriv z s))) s ∧
      0 < deriv (deriv f_r) s := by
    intro s hs hrad
    have hhalf : R / 2 < ‖spatialProj4 (z s)‖ := by linarith
    obtain ⟨hv0_s, hnull_s, _⟩ := hfar_props s hs hhalf
    rw [hf_r_def]
    exact S.g_end_null_geod_normSq_convex hR
      (hz_sm.contDiffAt (hO_end_open.mem_nhds hs)) hrad hv0_s hnull_s (hz_geod s hs)
  -- Unified no-excursion contradiction for `σ_dir : ℝ → ℝ` (`id` or `1 - ·`)
  have hno_excursion : ∀ (σ_dir : ℝ → ℝ) (y_init : Vec3),
      ContDiff ℝ (⊤ : ℕ∞) σ_dir →
      (∀ u ∈ Ioo (-δ_γ) (1 + δ_γ), σ_dir u ∈ Ioo (-δ_γ) (1 + δ_γ)) →
      (∀ u : ℝ, |deriv σ_dir u| = 1) →
      (∀ u : ℝ, deriv (deriv σ_dir) u = 0) →
      σ_dir 0 ∈ O_end →
      spatialProj4 (z (σ_dir 0)) = y_init →
      ‖y_init‖ = R →
      σ_dir 1 ∈ O_end →
      ‖spatialProj4 (z (σ_dir 1))‖ = R →
      deriv (f_r ∘ σ_dir) 0 < 0 := by
    intro σ_dir y_init hσ_cd hσ_maps hσ_d1_abs hσ_d2 h0_in hy_init hy_init_R h1_in hy_end_R
    by_contra hnot_neg
    have hdf0_nn : 0 ≤ deriv (f_r ∘ σ_dir) 0 := not_lt.mp hnot_neg
    let O_σ : Set ℝ := {u ∈ Ioo (-δ_γ) (1 + δ_γ) | σ_dir u ∈ O_end}
    have hO_σ_open : IsOpen O_σ :=
      isOpen_Ioo.inter (hO_end_open.preimage hσ_cd.continuous)
    let g_r : ℝ → ℝ := f_r ∘ σ_dir
    have hg_r_sm : ContDiffOn ℝ (⊤ : ℕ∞) g_r O_σ :=
      hf_r_sm.comp hσ_cd.contDiffOn (fun _ h => h.2)
    have hdg_r_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv g_r) O_σ :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
        (hg_r_sm.fderiv_of_isOpen hO_σ_open (m := (⊤ : ℕ∞)) (by simp))).congr (fun _ _ => rfl)
    have hddg_r_pos : ∀ u ∈ O_σ, 3 * R / 4 ≤ ‖spatialProj4 (z (σ_dir u))‖ →
        0 < deriv (deriv g_r) u := by
      intro u hu hrad
      have hdg_ev : ∀ᶠ w in 𝓝 u, deriv g_r w = deriv f_r (σ_dir w) * deriv σ_dir w := by
        filter_upwards [hO_σ_open.mem_nhds hu] with w hw
        have hf_d := (contDiffOn_differentiableAt_qh hO_end_open hf_r_sm hw.2).hasDerivAt
        have hσ_d := (contDiffAt_differentiableAt_qh (hσ_cd.contDiffAt (x := w))).hasDerivAt
        exact (HasDerivAt.scomp w hf_d hσ_d).deriv.trans (mul_comm _ _)
      have hdf_d := (contDiffOn_differentiableAt_qh hO_end_open hdf_r_sm hu.2).hasDerivAt
      have hσ_d := (contDiffAt_differentiableAt_qh (hσ_cd.contDiffAt (x := u))).hasDerivAt
      have hσ'_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv σ_dir) := by
        have heq : deriv σ_dir = fun w => fderiv ℝ σ_dir w (1 : ℝ) := funext fun _ => rfl
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
          (hσ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
      have hσ_d2_at : HasDerivAt (deriv σ_dir) (deriv (deriv σ_dir) u) u :=
        (contDiffAt_differentiableAt_qh (hσ'_cd.contDiffAt (x := u))).hasDerivAt
      have hprod_hd : HasDerivAt (fun w => deriv f_r (σ_dir w) * deriv σ_dir w)
          ((deriv σ_dir u * deriv (deriv f_r) (σ_dir u)) * deriv σ_dir u +
            deriv f_r (σ_dir u) * deriv (deriv σ_dir) u) u :=
        (HasDerivAt.scomp u hdf_d hσ_d).mul hσ_d2_at
      have hddg_eq : deriv (deriv g_r) u =
          (deriv σ_dir u) ^ 2 * deriv (deriv f_r) (σ_dir u) := by
        rw [(hprod_hd.congr_of_eventuallyEq hdg_ev).deriv, hσ_d2 u]
        ring
      have hsq_one : (deriv σ_dir u) ^ 2 = 1 := by
        rw [← sq_abs, hσ_d1_abs u, one_pow]
      rw [hddg_eq, hsq_one, one_mul]
      exact (hf_r_conv (σ_dir u) hu.2 hrad).2
    -- Open set `O_far_σ = {u ∈ O_σ | 3 R / 4 < ‖spatialProj4 (z (σ_dir u))‖}`
    let O_far_σ : Set ℝ :=
      {u ∈ O_σ | 3 * R / 4 < ‖spatialProj4 (z (σ_dir u))‖}
    have hO_far_σ_open : IsOpen O_far_σ := by
      have hcont_norm : ContinuousOn (fun u => ‖spatialProj4 (z (σ_dir u))‖) O_σ := by
        have hsp_cont : Continuous spatialProj4 := continuous_spatialProj4_e4
        exact continuous_norm.comp_continuousOn
          (hsp_cont.comp_continuousOn (hz_sm.continuousOn.comp hσ_cd.continuous.continuousOn
            (fun _ h => h.2)))
      exact hcont_norm.isOpen_inter_preimage hO_σ_open isOpen_Ioi
    have h0_far : (0 : ℝ) ∈ O_far_σ := by
      refine ⟨⟨⟨by linarith, by linarith⟩, h0_in⟩, ?_⟩
      rw [hy_init, hy_init_R]; linarith
    obtain ⟨ε_nb, hε_nb_pos, hball_far⟩ := Metric.isOpen_iff.mp hO_far_σ_open 0 h0_far
    let ε₁ : ℝ := min (ε_nb / 2) (min (1 / 2) (δ_γ / 2))
    have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε_nb_pos) (lt_min (by norm_num) (half_pos hδ_γ))
    have hε₁_lt_one : ε₁ < 1 := lt_of_le_of_lt (min_le_right _ _)
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hIcc_ε₁_far : Icc 0 ε₁ ⊆ O_far_σ := by
      intro u hu
      apply hball_far
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_nb_pos))
    have hmono_on_far : ∀ {T_end : ℝ}, 0 < T_end → Icc 0 T_end ⊆ O_far_σ →
        StrictMonoOn g_r (Icc 0 T_end) := by
      intro T_end hT_pos hsub_far
      have hdg_mono : StrictMonoOn (deriv g_r) (Icc 0 T_end) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 T_end)
          (hdg_r_sm.continuousOn.mono (fun u hu => (hsub_far hu).1)) ?_
        intro u hu
        rw [interior_Icc] at hu
        have hu_far := hsub_far ⟨hu.1.le, hu.2.le⟩
        exact hddg_r_pos u hu_far.1 hu_far.2.le
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 T_end)
        (hg_r_sm.continuousOn.mono (fun u hu => (hsub_far hu).1)) ?_
      intro u hu
      rw [interior_Icc] at hu
      have hlt : deriv g_r 0 < deriv g_r u :=
        hdg_mono ⟨le_rfl, hT_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
      linarith
    have hg0_eq : g_r 0 = R ^ 2 := by
      dsimp [g_r]; rw [hf_r_apply, hy_init, hy_init_R]
    have hg1_eq : g_r 1 = R ^ 2 := by
      dsimp [g_r]; rw [hf_r_apply, hy_end_R]
    have hg_ε₁_gt : R ^ 2 < g_r ε₁ := by
      rw [← hg0_eq]
      exact hmono_on_far hε₁_pos hIcc_ε₁_far ⟨le_rfl, hε₁_pos.le⟩ ⟨hε₁_pos.le, le_rfl⟩ hε₁_pos
    -- Exit time `u_* = sInf B` on `Icc ε₁ 1`
    let O_gt : Set ℝ := {u ∈ O_σ | R ^ 2 < g_r u}
    have hO_gt_open : IsOpen O_gt :=
      hg_r_sm.continuousOn.isOpen_inter_preimage hO_σ_open isOpen_Ioi
    let B : Set ℝ := Icc ε₁ 1 ∩ O_gtᶜ
    have hB_closed : IsClosed B := isClosed_Icc.inter hO_gt_open.isClosed_compl
    have h1_B : (1 : ℝ) ∈ B := by
      refine ⟨⟨hε₁_lt_one.le, le_rfl⟩, ?_⟩
      intro h1_gt
      have : R ^ 2 < g_r 1 := h1_gt.2
      rw [hg1_eq] at this
      exact lt_irrefl _ this
    have hB_bdd : BddBelow B := ⟨ε₁, fun _ hu => hu.1.1⟩
    let u_star : ℝ := sInf B
    have hu_star_B : u_star ∈ B := hB_closed.csInf_mem ⟨1, h1_B⟩ hB_bdd
    have hε₁_not_B : ε₁ ∉ B := by
      intro hmem
      exact hmem.2 ⟨(hIcc_ε₁_far ⟨hε₁_pos.le, le_rfl⟩).1, hg_ε₁_gt⟩
    have hε₁_lt_ustar : ε₁ < u_star :=
      lt_of_le_of_ne hu_star_B.1.1 (fun heq => hε₁_not_B (heq ▸ hu_star_B))
    have hu_star_le_one : u_star ≤ 1 := hu_star_B.1.2
    have hprefix : ∀ u ∈ Ico 0 u_star, u ∈ O_σ ∧ R ≤ ‖spatialProj4 (z (σ_dir u))‖ := by
      intro u hu
      by_cases hu_le : u ≤ ε₁
      · have hu_Icc : u ∈ Icc 0 ε₁ := ⟨hu.1, hu_le⟩
        refine ⟨(hIcc_ε₁_far hu_Icc).1, ?_⟩
        have hge : R ^ 2 ≤ g_r u := by
          rw [← hg0_eq]
          rcases eq_or_lt_of_le hu.1 with rfl | hpos
          · exact le_rfl
          · exact (hmono_on_far hε₁_pos hIcc_ε₁_far
              ⟨le_rfl, hε₁_pos.le⟩ hu_Icc hpos).le
        dsimp [g_r] at hge; rw [hf_r_apply] at hge
        nlinarith [norm_nonneg (spatialProj4 (z (σ_dir u))), hR_pos]
      · have hu_le' : ε₁ < u := lt_of_not_ge hu_le
        have hnotB : u ∉ B := fun hmem => not_lt_of_ge (csInf_le hB_bdd hmem) hu.2
        have hu_gt : u ∈ O_gt := by
          by_contra hnot_gt
          exact hnotB ⟨⟨hu_le'.le, hu.2.le.trans hu_star_le_one⟩, hnot_gt⟩
        refine ⟨hu_gt.1, ?_⟩
        have hge : R ^ 2 ≤ g_r u := hu_gt.2.le
        dsimp [g_r] at hge; rw [hf_r_apply] at hge
        nlinarith [norm_nonneg (spatialProj4 (z (σ_dir u))), hR_pos]
    -- Compact annulus confinement on `Ico 0 u_star`
    let A_ann : Set Vec3 := {y : Vec3 | R ≤ ‖y‖ ∧ ‖y‖ ≤ R + 3 * C_vel}
    have hA_sub_ext : A_ann ⊆ exteriorBall3 S.R_end :=
      fun _ hy => lt_of_lt_of_le hR_gt_end hy.1
    have hΦA_comp : IsCompact (S.Φ_end '' A_ann) :=
      S.isCompact_Φ_end_closedShell3 hR_gt_end
    have hprefix_in_A : ∀ u ∈ Ico 0 u_star, spatialProj4 (z (σ_dir u)) ∈ A_ann := by
      intro u hu
      refine ⟨(hprefix u hu).2, ?_⟩
      have hcoord_bd : ∀ i : Fin 3, |z (σ_dir u) i.succ - y_init i| ≤ C_vel := by
        intro i
        let c_i : ℝ → ℝ := fun w => z (σ_dir w) i.succ
        have hc_i_hd : ∀ w ∈ Icc 0 u,
            HasDerivAt c_i (deriv σ_dir w * deriv z (σ_dir w) i.succ) w := by
          intro w hw
          have hw_O : w ∈ O_σ := (hprefix w ⟨hw.1, lt_of_le_of_lt hw.2 hu.2⟩).1
          have hz_d := (contDiffOn_differentiableAt_qh hO_end_open hz_sm hw_O.2).hasDerivAt
          have hzi_d := (vec4_hasDerivAt_iff_coords.mp hz_d) i.succ
          have hσ_d := (contDiffAt_differentiableAt_qh (hσ_cd.contDiffAt (x := w))).hasDerivAt
          exact HasDerivAt.scomp w hzi_d hσ_d
        have hmvt := (convex_Icc 0 u).norm_image_sub_le_of_norm_deriv_le
          (C := C_vel)
          (fun w hw => (hc_i_hd w hw).differentiableAt)
          (fun w hw => by
            rw [(hc_i_hd w hw).deriv, Real.norm_eq_abs, abs_mul, hσ_d1_abs w, one_mul]
            have hw_pr := hprefix w ⟨hw.1, lt_of_le_of_lt hw.2 hu.2⟩
            have hhalf : R / 2 < ‖spatialProj4 (z (σ_dir w))‖ := by linarith [hw_pr.2]
            obtain ⟨_, _, hsp_le⟩ := hfar_props (σ_dir w) hw_pr.1.2 hhalf
            have hi_le : |deriv z (σ_dir w) i.succ| ≤ ‖spatialProj4 (deriv z (σ_dir w))‖ := by
              simpa [spatialProj4] using vec3_abs_coord_le_norm (spatialProj4 (deriv z (σ_dir w))) i
            rw [← hC_vel_def] at hsp_le; exact hi_le.trans hsp_le)
          ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hmvt
        have hc0_i : c_i 0 = y_init i := by
          have := congrArg (fun v : Vec3 => v i) hy_init
          simpa [c_i, spatialProj4] using this
        rw [hc0_i] at hmvt
        have hu_le_one : u ≤ 1 := hu.2.le.trans hu_star_le_one
        exact hmvt.trans (mul_le_of_le_one_right hC_vel_pos.le hu_le_one)
      have hdiff_le : ‖spatialProj4 (z (σ_dir u)) - y_init‖ ≤ 3 * C_vel :=
        spatialProj4_sub_norm_le_of_coord_le_qh hC_vel_pos hcoord_bd
      have htri := norm_add_le (spatialProj4 (z (σ_dir u)) - y_init) y_init
      rw [sub_add_cancel, hy_init_R] at htri
      linarith
    -- Pass to the limit `u → u_star⁻`
    have hu_star_ioo : u_star ∈ Ioo (-δ_γ) (1 + δ_γ) :=
      ⟨by linarith [hε₁_pos, hε₁_lt_ustar], by linarith [hu_star_le_one]⟩
    have hσ_ustar_ioo : σ_dir u_star ∈ Ioo (-δ_γ) (1 + δ_γ) := hσ_maps u_star hu_star_ioo
    have hsp_cont : Continuous spatialProj4 := continuous_spatialProj4_e4
    have htend_q : Tendsto (fun u => spatialProj4 (γ (σ_dir u)))
        (𝓝[<] u_star) (𝓝 (spatialProj4 (γ (σ_dir u_star)))) := by
      have hγ_ca : ContinuousAt γ (σ_dir u_star) :=
        (hγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hσ_ustar_ioo)).continuousAt
      exact (hsp_cont.continuousAt.comp (hγ_ca.comp hσ_cd.continuous.continuousAt)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hq_mem_ΦA : spatialProj4 (γ (σ_dir u_star)) ∈ S.Φ_end '' A_ann := by
      have hu_star_pos : 0 < u_star := lt_trans hε₁_pos hε₁_lt_ustar
      refine hΦA_comp.isClosed.mem_of_tendsto htend_q ?_
      filter_upwards [Ioo_mem_nhdsLT hu_star_pos] with u hu
      have hu_ico : u ∈ Ico 0 u_star := ⟨hu.1.le, hu.2⟩
      have hu_O := (hprefix u hu_ico).1
      have hsp_eq : spatialProj4 (γ (σ_dir u)) = S.Φ_end (spatialProj4 (z (σ_dir u))) := by
        rw [← hz_right (σ_dir u) hu_O.2, S.spatialProj4_endMap4]
      rw [hsp_eq]
      exact ⟨spatialProj4 (z (σ_dir u)), hprefix_in_A u hu_ico, rfl⟩
    obtain ⟨y_lim, hy_lim_A, hy_lim_eq⟩ := hq_mem_ΦA
    have hu_star_O : u_star ∈ O_σ := by
      refine ⟨hu_star_ioo, hσ_ustar_ioo, ?_⟩
      change spatialProj4 (γ (σ_dir u_star)) ∈ S.Q_end
      rw [← hy_lim_eq]
      exact S.Φ_end_maps (hA_sub_ext hy_lim_A)
    have hz_ustar_sp : spatialProj4 (z (σ_dir u_star)) = y_lim := by
      rw [hz_apply]
      dsimp [endMap4Inv]
      rw [spatialProj4_spacetimePoint4_e4, ← hy_lim_eq,
        S.Φ_end_left_inv y_lim (hA_sub_ext hy_lim_A)]
    have hIcc_ustar_far : Icc 0 u_star ⊆ O_far_σ := by
      intro u hu
      rcases lt_or_eq_of_le hu.2 with hlt | rfl
      · refine ⟨(hprefix u ⟨hu.1, hlt⟩).1, ?_⟩
        have hR_le := (hprefix u ⟨hu.1, hlt⟩).2
        linarith
      · refine ⟨hu_star_O, ?_⟩
        rw [hz_ustar_sp]
        have hR_le : R ≤ ‖y_lim‖ := hy_lim_A.1
        linarith
    have hu_star_pos : 0 < u_star := lt_trans hε₁_pos hε₁_lt_ustar
    have hg_ustar_gt : R ^ 2 < g_r u_star := by
      rw [← hg0_eq]
      exact hmono_on_far hu_star_pos hIcc_ustar_far
        ⟨le_rfl, hu_star_pos.le⟩ ⟨hu_star_pos.le, le_rfl⟩ hu_star_pos
    exact hu_star_B.2 ⟨hu_star_O, hg_ustar_gt⟩
  -- Apply `hno_excursion` forward (`σ_dir = id`) and backward (`σ_dir = fun u => 1 - u`)
  have hfwd : deriv f_r 0 < 0 := by
    have h := hno_excursion (fun u => u) y₁ contDiff_id (fun _ hu => hu)
      (fun u => by rw [deriv_id'']; exact abs_one)
      (fun u => by simp [deriv_id''])
      h0_O (by rw [hz0_eq]; exact spatialProj4_spacetimePoint4_e4 t₁ y₁) hy₁
      h1_O (by rw [hz1_eq, spatialProj4_spacetimePoint4_e4]; exact hy₂)
    exact h
  have hbwd : deriv (fun u => f_r (1 - u)) 0 < 0 := by
    let rev : ℝ → ℝ := fun u => 1 - u
    have hrev_d1 : ∀ u : ℝ, deriv rev u = -1 := fun u => by
      exact ((hasDerivAt_id u).const_sub (1 : ℝ)).deriv
    have hrev_d2 : ∀ u : ℝ, deriv (deriv rev) u = 0 := by
      have heq : deriv rev = fun _ => (-1 : ℝ) := funext hrev_d1
      intro u; rw [heq]; simp
    exact hno_excursion rev y₂ (contDiff_const.sub contDiff_id)
      (fun u hu => ⟨by dsimp [rev]; linarith [hu.2], by dsimp [rev]; linarith [hu.1]⟩)
      (fun u => by rw [hrev_d1 u, abs_neg, abs_one])
      hrev_d2
      (by dsimp [rev]; rw [sub_zero]; exact h1_O)
      (by dsimp [rev]; rw [sub_zero, hz1_eq]; exact spatialProj4_spacetimePoint4_e4 t₂ y₂) hy₂
      (by dsimp [rev]; rw [sub_self]; exact h0_O)
      (by dsimp [rev]; rw [sub_self, hz0_eq, spatialProj4_spacetimePoint4_e4]; exact hy₁)
  have hdf0_val : deriv f_r 0 = 2 * @inner ℝ Vec3 _ y₁ (spatialProj4 (deriv z 0)) := by
    have h1 := (hf_r_conv 0 h0_O (by rw [hz0_eq, spatialProj4_spacetimePoint4_e4, hy₁]; linarith)).1.deriv
    rwa [hz0_eq, spatialProj4_spacetimePoint4_e4] at h1
  have hdf1_val : deriv (fun u => f_r (1 - u)) 0 =
      -2 * @inner ℝ Vec3 _ y₂ (spatialProj4 (deriv z 1)) := by
    have hrad1_ok : 3 * R / 4 ≤ ‖spatialProj4 (z 1)‖ := by
      rw [hz1_eq]; dsimp [z₁_pt]; rw [spatialProj4_spacetimePoint4_e4, hy₂]; linarith
    have hf1_hd := (hf_r_conv 1 h1_O hrad1_ok).1
    have hrev0 : HasDerivAt (fun u : ℝ => 1 - u) (-1 : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have hf1_hd' : HasDerivAt f_r
        (2 * @inner ℝ Vec3 _ (spatialProj4 (z 1)) (spatialProj4 (deriv z 1)))
        ((fun u : ℝ => 1 - u) 0) := by
      dsimp only; rw [sub_zero]; exact hf1_hd
    have hcomp := HasDerivAt.comp (0 : ℝ) hf1_hd' hrev0
    change deriv (f_r ∘ HSub.hSub (1 : ℝ)) 0 = _
    rw [hcomp.deriv, hz1_eq]
    dsimp [z₁_pt]
    rw [spatialProj4_spacetimePoint4_e4]
    ring
  refine ⟨deriv z 0, deriv z 1, ?_, hv0_pos0, ?_, by linarith, ?_, hv0_pos1, ?_, by linarith⟩
  · change fderiv ℝ S.endMap4 z₀_pt (deriv z 0) = deriv γ 0
    rw [← hz0_eq]; exact hz_fderiv 0 h0_O
  · change quadForm4 (S.g_end z₀_pt) (deriv z 0) = 0
    rwa [← hz0_eq]
  · change fderiv ℝ S.endMap4 z₁_pt (deriv z 1) = deriv γ 1
    rw [← hz1_eq]; exact hz_fderiv 1 h1_O
  · change quadForm4 (S.g_end z₁_pt) (deriv z 1) = 0
    rwa [← hz1_eq]


/-- First-variation endpoint sphere orthogonality: any flight-time-minimizing future-directed null
geodesic between `{t₁} × S²_R` and `{t₂} × S²_R` meets both asymptotic spheres orthogonally. -/
lemma sphere_minimizing_geodesic_endpoint_orth
    {R : ℝ} (hR : S.asympRadius ≤ R)
    {δ_γ : ℝ} (_hδ_γ : 0 < δ_γ)
    {γ : ℝ → Vec4}
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ_γ) (1 + δ_γ)))
    (hγ_maps : MapsTo γ (Ioo (-δ_γ) (1 + δ_γ)) S.exteriorDomain)
    (hγ_geod : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ),
      covAccelVec4 S.g (γ s) (deriv γ s) (deriv (deriv γ) s) = 0)
    (hγ_null : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ), quadForm4 (S.g (γ s)) (deriv γ s) = 0)
    (hγ_fut : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ), 0 < dirDeriv4 S.ϑ (γ s) (deriv γ s))
    {t₁ t₂ : ℝ} {y₁ y₂ : Vec3} (hy₁ : ‖y₁‖ = R) (hy₂ : ‖y₂‖ = R)
    (hγ0 : γ 0 = S.endMap4 (spacetimePoint4 t₁ y₁))
    (hγ1 : γ 1 = S.endMap4 (spacetimePoint4 t₂ y₂))
    {v₀_end v₁_end : Vec4}
    (hfv₀ : fderiv ℝ S.endMap4 (spacetimePoint4 t₁ y₁) v₀_end = deriv γ 0)
    (hfv₁ : fderiv ℝ S.endMap4 (spacetimePoint4 t₂ y₂) v₁_end = deriv γ 1)
    {ε_adm : ℝ} (hε_adm : 0 < ε_adm)
    (hno_shorter :
      ¬ ∃ (t₁' t₂' : ℝ) (y₁' y₂' : Vec3) (c_adm : ℝ → Vec4),
        ‖y₁'‖ = R ∧ ‖y₂'‖ = R ∧ t₂' - t₁' < t₂ - t₁ ∧
        IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_adm ∧
        c_adm 0 = S.endMap4 (spacetimePoint4 t₁' y₁') ∧
        c_adm 1 = S.endMap4 (spacetimePoint4 t₂' y₂') ∧
        (∀ s ∈ Icc (0 : ℝ) 1, dist (c_adm s) (γ s) < ε_adm)) :
    (∀ w : Vec3, @inner ℝ Vec3 _ y₁ w = 0 →
      bilinForm4 (S.g_end (spacetimePoint4 t₁ y₁)) v₀_end (spacetimePoint4 0 w) = 0) ∧
    (∀ w : Vec3, @inner ℝ Vec3 _ y₂ w = 0 →
      bilinForm4 (S.g_end (spacetimePoint4 t₂ y₂)) v₁_end (spacetimePoint4 0 w) = 0) := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) S.exteriorDomain :=
    fun μ ν => S.vacuum.smooth μ ν
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun x hx => S.vacuum.lorentzian x hx
  have hU_end_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hz₀_end : spacetimePoint4 t₁ y₁ ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change S.R_end < ‖spatialProj4 (spacetimePoint4 t₁ y₁)‖
    rw [spatialProj4_spacetimePoint4_e4, hy₁]
    exact lt_of_lt_of_le S.asympRadius_gt_R_end hR
  have hz₁_end : spacetimePoint4 t₂ y₂ ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change S.R_end < ‖spatialProj4 (spacetimePoint4 t₂ y₂)‖
    rw [spatialProj4_spacetimePoint4_e4, hy₂]
    exact lt_of_lt_of_le S.asympRadius_gt_R_end hR
  have hEnd_d₀ : DifferentiableAt ℝ S.endMap4 (spacetimePoint4 t₁ y₁) :=
    contDiffOn_differentiableAt_qh hU_end_open S.contDiffOn_endMap4 hz₀_end
  have hEnd_d₁ : DifferentiableAt ℝ S.endMap4 (spacetimePoint4 t₂ y₂) :=
    contDiffOn_differentiableAt_qh hU_end_open S.contDiffOn_endMap4 hz₁_end
  have hγ'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Ioo (-δ_γ) (1 + δ_γ)) :=
    contDiffOn_deriv_vec4_qh isOpen_Ioo hγ_sm
  have hγ'_par : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ),
      covDerivCurveVec4 S.g (γ s) (deriv γ s) (deriv γ s) (deriv (deriv γ) s) = 0 := by
    intro s hs; rw [covDerivCurveVec4_self_eq_covAccelVec4]; exact hγ_geod s hs
  refine ⟨?_, ?_⟩
  · intro w_raw hw_orth
    by_contra hp_ne
    have hw_ne : w_raw ≠ 0 := by
      intro h0; apply hp_ne; rw [h0]
      have hsp0 : spacetimePoint4 0 (0 : Vec3) = 0 := by
        ext μ; cases μ using Fin.cases <;> rfl
      rw [hsp0]; unfold bilinForm4; simp
    have hwn_pos : 0 < ‖w_raw‖ := norm_pos_iff.mpr hw_ne
    obtain ⟨p_raw, hp_raw_def⟩ :
        ∃ p : ℝ, p = bilinForm4 (S.g_end (spacetimePoint4 t₁ y₁)) v₀_end
          (spacetimePoint4 0 w_raw) := ⟨_, rfl⟩
    let α_sc : ℝ := if 0 < p_raw then 1 / ‖w_raw‖ else -(1 / ‖w_raw‖)
    obtain ⟨w, hw_def⟩ : ∃ w₀ : Vec3, w₀ = α_sc • w_raw := ⟨_, rfl⟩
    have hyw : @inner ℝ Vec3 _ y₁ w = 0 := by
      rw [hw_def, real_inner_smul_right, hw_orth, mul_zero]
    have hw_norm : ‖w‖ = 1 := by
      rw [hw_def, norm_smul]
      dsimp [α_sc]
      split_ifs <;> simp [inv_mul_cancel₀ (ne_of_gt hwn_pos)]
    obtain ⟨V₀, hV₀_def⟩ :
        ∃ v : Vec4, v = fderiv ℝ S.endMap4 (spacetimePoint4 t₁ y₁) (spacetimePoint4 0 w) := ⟨_, rfl⟩
    obtain ⟨η, hη_def⟩ : ∃ e : ℝ, e = bilinForm4 (S.g (γ 0)) V₀ (deriv γ 0) := ⟨_, rfl⟩
    have hη_pos : 0 < η := by
      have hsp_lin : spacetimePoint4 0 w = α_sc • spacetimePoint4 0 w_raw := by
        rw [hw_def]; ext μ; cases μ using Fin.cases with
        | zero => simp [spacetimePoint4]
        | succ _ => rfl
      have hpb : η = α_sc * p_raw := by
        rw [hη_def, hγ0, ← hfv₀,
          bilinForm4_symm_of_isSymm (hg_lor _ (S.endMap4_maps_exterior hz₀_end)).isSymm,
          hV₀_def, ← pullbackSym2_4_bilinForm4_eq hEnd_d₀, hsp_lin,
          bilinForm4_smul_right_qh]
        change α_sc * bilinForm4 (S.g_end (spacetimePoint4 t₁ y₁)) v₀_end (spacetimePoint4 0 w_raw) =
          α_sc * p_raw
        rw [← hp_raw_def]
      rw [hpb]; dsimp [α_sc]
      split_ifs with hp_gt
      · exact mul_pos (one_div_pos.mpr hwn_pos) hp_gt
      · have hp_lt : p_raw < 0 := lt_of_le_of_ne (le_of_not_gt hp_gt) (hp_raw_def ▸ hp_ne)
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos (one_div_pos.mpr hwn_pos)) hp_lt
    obtain ⟨δ_p, e_p, hδ_p_pos, ha_p, hb_p, he_p_sm, he_p_0, he_p_par⟩ :=
      exists_parallel_transport_along_curve4 S.isOpen_exteriorDomain hg_sm hg_lor
        (a := -δ_γ) (b := 1 + δ_γ) (by linarith) (by linarith) hγ_sm hγ_maps V₀
    have hsub_p : Ioo (-δ_p) (1 + δ_p) ⊆ Ioo (-δ_γ) (1 + δ_γ) :=
      fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have he_p_pair : ∀ s ∈ Ioo (-δ_p) (1 + δ_p),
        bilinForm4 (S.g (γ s)) (e_p s) (deriv γ s) = η := by
      intro s hs
      have h := parallel_transport_preserves_bilinForm4 S.isOpen_exteriorDomain hg_sm hg_lor
        hδ_p_pos (hγ_sm.mono hsub_p) (hγ_maps.mono_left hsub_p)
        he_p_sm (hγ'_sm.mono hsub_p) he_p_par (fun u hu => hγ'_par u (hsub_p hu)) hs
      rwa [he_p_0, ← hη_def] at h
    let c₀ : ℝ → Vec4 := S.sphereEndCurve4 R t₁ (-1 / (10 * R)) y₁ w
    let c₁ : ℝ → Vec4 := fun _ => γ 1
    obtain ⟨hc₀_cd, hy_c₀, hc₀_0, hdc₀_0⟩ :=
      (S.sphere_curve_covAccel_bounds hR t₁ hy₁ hyw
        (by rw [hw_norm]; norm_num) (by rw [hw_norm]; norm_num)).1 (-1 / (10 * R))
    let V : ℝ → Vec4 := fun s => (1 - s) • e_p s
    let W : ℝ → Vec4 := fun s => (1 - s) • deriv (deriv c₀) 0
    have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V (Ioo (-δ_p) (1 + δ_p)) := by
      refine contDiffOn_vec4_of_coords_qh fun μ => ?_
      change ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (1 - s) * e_p s μ) (Ioo (-δ_p) (1 + δ_p))
      exact (contDiffOn_const.sub contDiffOn_id).mul
        ((vec4CoordCLM μ).contDiff.comp_contDiffOn he_p_sm)
    have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W (Ioo (-δ_p) (1 + δ_p)) := by
      refine contDiffOn_vec4_of_coords_qh fun μ => ?_
      change ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (1 - s) * deriv (deriv c₀) 0 μ) (Ioo (-δ_p) (1 + δ_p))
      exact (contDiffOn_const.sub contDiffOn_id).mul contDiffOn_const
    have hd1_neg : ∀ s ∈ Icc (0 : ℝ) 1,
        deriv (fun u => twoParamEnergy4 S.g γ V W c₀ c₁ u s) 0 < 0 := by
      intro s hs
      have hs_ioo : s ∈ Ioo (-δ_p) (1 + δ_p) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd_energy := (two_param_energy_derivs_at_zero4 S.isOpen_exteriorDomain hg_sm hg_lor
        hδ_p_pos (hγ_sm.mono hsub_p) (hγ_maps.mono_left hsub_p)
        hV_sm hW_sm hc₀_cd.contDiffOn contDiffOn_const
        (by rw [hc₀_0, hγ0])
        (by dsimp [V]; rw [sub_zero, one_smul, he_p_0, hV₀_def, hdc₀_0])
        (by dsimp [W]; rw [sub_zero, one_smul])
        rfl (by dsimp [c₁, V]; simp) (by dsimp [c₁, W]; simp)
        (fun u hu => hγ_geod u (hsub_p hu)) hs_ioo).1
      have hev_lin : (fun τ => bilinForm4 (S.g (γ τ)) (V τ) (deriv γ τ)) =ᶠ[𝓝 s]
          fun τ => (1 - τ) * η := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_ioo] with τ hτ
        dsimp [V]; rw [bilinForm4_smul_left_qh, he_p_pair τ hτ]
      have hd_lin : HasDerivAt (fun τ : ℝ => (1 - τ) * η) (-η) s := by
        simpa using ((hasDerivAt_id s).const_sub (1 : ℝ)).mul_const η
      rw [hd_energy, (hd_lin.congr_of_eventuallyEq hev_lin).deriv]
      linarith
    obtain ⟨δ₁, hδ₁_pos, _, hcausal⟩ :=
      S.exists_causalIn4_of_twoParamVar_neg_jet4 hδ_p_pos hε_adm
        (hγ_sm.mono hsub_p) (hγ_maps.mono_left hsub_p)
        hV_sm hW_sm hc₀_cd.contDiffOn contDiffOn_const
        (by rw [hc₀_0, hγ0]) rfl
        (fun s hs => hγ_null s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (fun s hs => hγ_fut s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (Or.inl hd1_neg)
    let u₀ : ℝ := δ₁ / 2
    have hu₀_mem : u₀ ∈ Ioo (0 : ℝ) δ₁ := ⟨half_pos hδ₁_pos, half_lt_self hδ₁_pos⟩
    obtain ⟨c_adm, hpiece_u₀, hc0_u₀, hc1_u₀, hdist_u₀⟩ := hcausal u₀ hu₀_mem
    dsimp [c₀, c₁, sphereEndCurve4] at hc0_u₀ hc1_u₀
    rw [hγ1] at hc1_u₀
    apply hno_shorter
    refine ⟨t₁ - (1 / 2 : ℝ) * (-1 / (10 * R)) * u₀ ^ 2, t₂,
      (R / Real.sqrt (R ^ 2 + u₀ ^ 2 * ‖w‖ ^ 2)) • (y₁ + u₀ • w), y₂, c_adm,
      hy_c₀ u₀, hy₂, ?_, hpiece_u₀, hc0_u₀, hc1_u₀, hdist_u₀⟩
    have hpos_shift : 0 < u₀ ^ 2 / (20 * R) := by
      have : 0 < u₀ := hu₀_mem.1
      positivity
    have heq_t : t₁ - (1 / 2 : ℝ) * (-1 / (10 * R)) * u₀ ^ 2 = t₁ + u₀ ^ 2 / (20 * R) := by
      field_simp [ne_of_gt hR_pos]; ring
    rw [heq_t]; linarith
  · intro w_raw hw_orth
    by_contra hp_ne
    have hw_ne : w_raw ≠ 0 := by
      intro h0; apply hp_ne; rw [h0]
      have hsp0 : spacetimePoint4 0 (0 : Vec3) = 0 := by
        ext μ; cases μ using Fin.cases <;> rfl
      rw [hsp0]; unfold bilinForm4; simp
    have hwn_pos : 0 < ‖w_raw‖ := norm_pos_iff.mpr hw_ne
    obtain ⟨p_raw, hp_raw_def⟩ :
        ∃ p : ℝ, p = bilinForm4 (S.g_end (spacetimePoint4 t₂ y₂)) v₁_end
          (spacetimePoint4 0 w_raw) := ⟨_, rfl⟩
    let α_sc : ℝ := if 0 < p_raw then -(1 / ‖w_raw‖) else 1 / ‖w_raw‖
    obtain ⟨w, hw_def⟩ : ∃ w₀ : Vec3, w₀ = α_sc • w_raw := ⟨_, rfl⟩
    have hyw : @inner ℝ Vec3 _ y₂ w = 0 := by
      rw [hw_def, real_inner_smul_right, hw_orth, mul_zero]
    have hw_norm : ‖w‖ = 1 := by
      rw [hw_def, norm_smul]
      dsimp [α_sc]
      split_ifs <;> simp [inv_mul_cancel₀ (ne_of_gt hwn_pos)]
    obtain ⟨V₁, hV₁_def⟩ :
        ∃ v : Vec4, v = fderiv ℝ S.endMap4 (spacetimePoint4 t₂ y₂) (spacetimePoint4 0 w) := ⟨_, rfl⟩
    obtain ⟨η, hη_def⟩ : ∃ e : ℝ, e = -bilinForm4 (S.g (γ 1)) V₁ (deriv γ 1) := ⟨_, rfl⟩
    have hη_pos : 0 < η := by
      have hsp_lin : spacetimePoint4 0 w = α_sc • spacetimePoint4 0 w_raw := by
        rw [hw_def]; ext μ; cases μ using Fin.cases with
        | zero => simp [spacetimePoint4]
        | succ _ => rfl
      have hpb : bilinForm4 (S.g (γ 1)) V₁ (deriv γ 1) = α_sc * p_raw := by
        rw [hγ1, ← hfv₁,
          bilinForm4_symm_of_isSymm (hg_lor _ (S.endMap4_maps_exterior hz₁_end)).isSymm,
          hV₁_def, ← pullbackSym2_4_bilinForm4_eq hEnd_d₁, hsp_lin,
          bilinForm4_smul_right_qh]
        change α_sc * bilinForm4 (S.g_end (spacetimePoint4 t₂ y₂)) v₁_end (spacetimePoint4 0 w_raw) =
          α_sc * p_raw
        rw [← hp_raw_def]
      have hneg : bilinForm4 (S.g (γ 1)) V₁ (deriv γ 1) < 0 := by
        rw [hpb]; dsimp [α_sc]
        split_ifs with hp_gt
        · exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.mpr hwn_pos)) hp_gt
        · have hp_lt : p_raw < 0 := lt_of_le_of_ne (le_of_not_gt hp_gt) (hp_raw_def ▸ hp_ne)
          exact mul_neg_of_pos_of_neg (one_div_pos.mpr hwn_pos) hp_lt
      rw [hη_def]; linarith
    obtain ⟨δ_p, e_p, hδ_p_pos, ha_p, hb_p, he_p_sm, he_p_1, he_p_par⟩ :=
      exists_parallel_transport_from_one4 S.isOpen_exteriorDomain hg_sm hg_lor
        (a := -δ_γ) (b := 1 + δ_γ) (by linarith) (by linarith) hγ_sm hγ_maps V₁
    have hsub_p : Ioo (-δ_p) (1 + δ_p) ⊆ Ioo (-δ_γ) (1 + δ_γ) :=
      fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have he_p_pair : ∀ s ∈ Ioo (-δ_p) (1 + δ_p),
        bilinForm4 (S.g (γ s)) (e_p s) (deriv γ s) = -η := by
      intro s hs
      have h_at_s := parallel_transport_preserves_bilinForm4 S.isOpen_exteriorDomain hg_sm hg_lor
        hδ_p_pos (hγ_sm.mono hsub_p) (hγ_maps.mono_left hsub_p)
        he_p_sm (hγ'_sm.mono hsub_p) he_p_par (fun u hu => hγ'_par u (hsub_p hu)) hs
      have h_at_1 := parallel_transport_preserves_bilinForm4 S.isOpen_exteriorDomain hg_sm hg_lor
        hδ_p_pos (hγ_sm.mono hsub_p) (hγ_maps.mono_left hsub_p)
        he_p_sm (hγ'_sm.mono hsub_p) he_p_par (fun u hu => hγ'_par u (hsub_p hu))
        (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ Ioo (-δ_p) (1 + δ_p))
      rw [h_at_s, ← h_at_1, he_p_1, hη_def, neg_neg]
    let c₀ : ℝ → Vec4 := fun _ => γ 0
    let c₁ : ℝ → Vec4 := S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ w
    obtain ⟨hc₁_cd, hy_c₁, hc₁_0, hdc₁_0⟩ :=
      (S.sphere_curve_covAccel_bounds hR t₂ hy₂ hyw
        (by rw [hw_norm]; norm_num) (by rw [hw_norm]; norm_num)).1 (1 / (10 * R))
    let V : ℝ → Vec4 := fun s => s • e_p s
    let W : ℝ → Vec4 := fun s => s • deriv (deriv c₁) 0
    have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V (Ioo (-δ_p) (1 + δ_p)) := by
      refine contDiffOn_vec4_of_coords_qh fun μ => ?_
      change ContDiffOn ℝ (⊤ : ℕ∞) (fun s => s * e_p s μ) (Ioo (-δ_p) (1 + δ_p))
      exact contDiffOn_id.mul ((vec4CoordCLM μ).contDiff.comp_contDiffOn he_p_sm)
    have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W (Ioo (-δ_p) (1 + δ_p)) := by
      refine contDiffOn_vec4_of_coords_qh fun μ => ?_
      change ContDiffOn ℝ (⊤ : ℕ∞) (fun s => s * deriv (deriv c₁) 0 μ) (Ioo (-δ_p) (1 + δ_p))
      exact contDiffOn_id.mul contDiffOn_const
    have hd1_neg : ∀ s ∈ Icc (0 : ℝ) 1,
        deriv (fun u => twoParamEnergy4 S.g γ V W c₀ c₁ u s) 0 < 0 := by
      intro s hs
      have hs_ioo : s ∈ Ioo (-δ_p) (1 + δ_p) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd_energy := (two_param_energy_derivs_at_zero4 S.isOpen_exteriorDomain hg_sm hg_lor
        hδ_p_pos (hγ_sm.mono hsub_p) (hγ_maps.mono_left hsub_p)
        hV_sm hW_sm contDiffOn_const hc₁_cd.contDiffOn
        rfl (by dsimp [c₀, V]; simp) (by dsimp [c₀, W]; simp)
        (by rw [hc₁_0, hγ1])
        (by dsimp [V]; rw [one_smul, he_p_1, hV₁_def, hdc₁_0])
        (by dsimp [W]; rw [one_smul])
        (fun u hu => hγ_geod u (hsub_p hu)) hs_ioo).1
      have hev_lin : (fun τ => bilinForm4 (S.g (γ τ)) (V τ) (deriv γ τ)) =ᶠ[𝓝 s]
          fun τ => τ * (-η) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_ioo] with τ hτ
        dsimp [V]; rw [bilinForm4_smul_left_qh, he_p_pair τ hτ]
      have hd_lin : HasDerivAt (fun τ : ℝ => τ * (-η)) (-η) s := by
        simpa using (hasDerivAt_id s).mul_const (-η)
      rw [hd_energy, (hd_lin.congr_of_eventuallyEq hev_lin).deriv]
      linarith
    obtain ⟨δ₁, hδ₁_pos, _, hcausal⟩ :=
      S.exists_causalIn4_of_twoParamVar_neg_jet4 hδ_p_pos hε_adm
        (hγ_sm.mono hsub_p) (hγ_maps.mono_left hsub_p)
        hV_sm hW_sm contDiffOn_const hc₁_cd.contDiffOn
        rfl (by rw [hc₁_0, hγ1])
        (fun s hs => hγ_null s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (fun s hs => hγ_fut s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (Or.inl hd1_neg)
    let u₀ : ℝ := δ₁ / 2
    have hu₀_mem : u₀ ∈ Ioo (0 : ℝ) δ₁ := ⟨half_pos hδ₁_pos, half_lt_self hδ₁_pos⟩
    obtain ⟨c_adm, hpiece_u₀, hc0_u₀, hc1_u₀, hdist_u₀⟩ := hcausal u₀ hu₀_mem
    dsimp [c₀, c₁, sphereEndCurve4] at hc0_u₀ hc1_u₀
    rw [hγ0] at hc0_u₀
    apply hno_shorter
    refine ⟨t₁, t₂ - (1 / 2 : ℝ) * (1 / (10 * R)) * u₀ ^ 2,
      y₁, (R / Real.sqrt (R ^ 2 + u₀ ^ 2 * ‖w‖ ^ 2)) • (y₂ + u₀ • w), c_adm,
      hy₁, hy_c₁ u₀, ?_, hpiece_u₀, hc0_u₀, hc1_u₀, hdist_u₀⟩
    have : 0 < (1 / 2 : ℝ) * (1 / (10 * R)) * u₀ ^ 2 := by
      have : 0 < u₀ := hu₀_mem.1
      positivity
    linarith

/-- Projection of a `S.g(p₁)`-unit screen vector `X ⊥ L₁` at `p₁ = S.endMap4 (t₂, y₂)` (`‖y₂‖ = R`)
onto `T_{p₁}(S.endMap4 ({t₂} × S²_R))` along the sphere-orthogonal null direction `L₁`. -/
lemma sphere_end_screen_projection
    {R : ℝ} (hR : S.asympRadius ≤ R) (t₂ : ℝ) {y₂ : Vec3} (hy₂ : ‖y₂‖ = R)
    {p₁ L₁ v₁_end X : Vec4}
    (hp₁ : p₁ = S.endMap4 (spacetimePoint4 t₂ y₂))
    (hfv₁ : fderiv ℝ S.endMap4 (spacetimePoint4 t₂ y₂) v₁_end = L₁)
    (hv₁_pos : 0 < v₁_end 0)
    (hv₁_null : quadForm4 (S.g_end (spacetimePoint4 t₂ y₂)) v₁_end = 0)
    (hrad₁ : 0 ≤ @inner ℝ Vec3 _ y₂ (spatialProj4 v₁_end))
    (horth₁ : ∀ w : Vec3, @inner ℝ Vec3 _ y₂ w = 0 →
      bilinForm4 (S.g_end (spacetimePoint4 t₂ y₂)) v₁_end (spacetimePoint4 0 w) = 0)
    (hL₁_null : quadForm4 (S.g p₁) L₁ = 0)
    (hX_unit : quadForm4 (S.g p₁) X = 1)
    (hX_orth : bilinForm4 (S.g p₁) X L₁ = 0) :
    ∃ (u₁ : Vec3) (c_sc : ℝ),
      @inner ℝ Vec3 _ y₂ u₁ = 0 ∧
      (9 / 10 : ℝ) ≤ ‖u₁‖ ∧ ‖u₁‖ ≤ 11 / 10 ∧
      X - c_sc • L₁ = fderiv ℝ S.endMap4 (spacetimePoint4 t₂ y₂) (spacetimePoint4 0 u₁) := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun x hx => S.vacuum.lorentzian x hx
  have hU_end_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hQ_end_cyl_open : IsOpen (stationaryCylinder4 S.Q_end) :=
    isOpen_stationaryCylinder4_e4 S.Q_end_open
  obtain ⟨z₁, hz₁_def⟩ : ∃ z : Vec4, z = spacetimePoint4 t₂ y₂ := ⟨_, rfl⟩
  have hz₁_half : R / 2 < ‖spatialProj4 z₁‖ := by
    rw [hz₁_def, spatialProj4_spacetimePoint4_e4, hy₂]; linarith
  obtain ⟨hz₁_end, hclose₁, _, _⟩ := S.g_end_far_bounds hR hz₁_half
  have hp₁_ext : p₁ ∈ S.exteriorDomain := by
    rw [hp₁, ← hz₁_def]; exact S.endMap4_maps_exterior hz₁_end
  have hp₁_Qend : p₁ ∈ stationaryCylinder4 S.Q_end := by
    rw [hp₁, ← hz₁_def]; exact S.endMap4_maps hz₁_end
  have hEnd_d₁ : DifferentiableAt ℝ S.endMap4 z₁ :=
    contDiffOn_differentiableAt_qh hU_end_open S.contDiffOn_endMap4 hz₁_end
  have hEndInv_d₁ : DifferentiableAt ℝ S.endMap4Inv p₁ :=
    contDiffOn_differentiableAt_qh hQ_end_cyl_open S.contDiffOn_endMap4Inv hp₁_Qend
  have hEnd_comp_inv₁ : fderiv ℝ S.endMap4 z₁ (fderiv ℝ S.endMap4Inv p₁ X) = X := by
    have hz1_inv : S.endMap4Inv p₁ = z₁ := by
      rw [hp₁, ← hz₁_def]; exact S.endMap4_left_inv hz₁_end
    have hEnd_f1 : HasFDerivAt S.endMap4 (fderiv ℝ S.endMap4 z₁) (S.endMap4Inv p₁) := by
      rw [hz1_inv]; exact hEnd_d₁.hasFDerivAt
    have hcomp := hEnd_f1.comp p₁ hEndInv_d₁.hasFDerivAt
    have hev : id =ᶠ[𝓝 p₁] (S.endMap4 ∘ S.endMap4Inv) := by
      filter_upwards [hQ_end_cyl_open.mem_nhds hp₁_Qend] with x hx
      exact (S.endMap4_right_inv hx).symm
    have hid := (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id p₁)
    exact congrArg (fun L : Vec4 →L[ℝ] Vec4 => L X) hid
  -- Nonvanishing of `bilinForm4 (S.g_end z₁) v₁_end (spacetimePoint4 0 y₂)`
  have hpair_y₂_ne : bilinForm4 (S.g_end z₁) v₁_end (spacetimePoint4 0 y₂) ≠ 0 := by
    have hv₁_null' : quadForm4 (S.g_end (spacetimePoint4 t₂ y₂)) v₁_end = 0 := hv₁_null
    have hrad_lo := S.g_end_null_orth_sphere_radial_abs hR hy₂ hv₁_pos hv₁_null' horth₁
    obtain ⟨_, _, hv₁_bd, _, _⟩ :=
      S.g_end_null_vel_and_energy_bounds hR hz₁_half hv₁_pos (hz₁_def ▸ hv₁_null)
    have hinner_pos : (95 / 100 : ℝ) * R * v₁_end 0 ≤ @inner ℝ Vec3 _ y₂ (spatialProj4 v₁_end) := by
      have hnn : 0 ≤ @inner ℝ Vec3 _ y₂ (spatialProj4 v₁_end) / R := div_nonneg hrad₁ hR_pos.le
      rw [abs_of_nonneg hnn, le_div_iff₀ hR_pos] at hrad_lo
      linarith
    have hsum_v₁ : ∑ μ : Fin 4, |v₁_end μ| ≤ (44 / 10 : ℝ) * v₁_end 0 := by
      rw [Fin.sum_univ_four]
      have h0 := hv₁_bd 0; have h1 := hv₁_bd 1; have h2 := hv₁_bd 2; have h3 := hv₁_bd 3
      linarith
    have hsum_y₂ : ∑ ν : Fin 4, |(spacetimePoint4 0 y₂ : Vec4) ν| ≤ 3 * R := by
      simpa [hy₂] using sum_abs_spacetimePoint4_zero_le_qh y₂
    have hdiff_b := bilinForm4_close_minkowski_diff_qh hclose₁ v₁_end (spacetimePoint4 0 y₂)
    rw [minkowski_pair_spacetimePoint4_zero_qh] at hdiff_b
    have herr_le :
        (1 / 2000 : ℝ) * (∑ μ : Fin 4, |v₁_end μ|) *
          (∑ ν : Fin 4, |(spacetimePoint4 0 y₂ : Vec4) ν|) ≤
        (1 / 100 : ℝ) * R * v₁_end 0 := by
      have hprod : (∑ μ : Fin 4, |v₁_end μ|) *
          (∑ ν : Fin 4, |(spacetimePoint4 0 y₂ : Vec4) ν|) ≤
          ((44 / 10 : ℝ) * v₁_end 0) * (3 * R) :=
        mul_le_mul hsum_v₁ hsum_y₂
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      nlinarith [hR_pos, hv₁_pos]
    have hpos_b : 0 < bilinForm4 (S.g_end z₁) v₁_end (spacetimePoint4 0 y₂) := by
      have h1 := (abs_le.mp (hdiff_b.trans herr_le)).1
      have : 0 < R * v₁_end 0 := mul_pos hR_pos hv₁_pos
      linarith
    exact ne_of_gt hpos_b
  obtain ⟨X_hat, hX_hat_def⟩ : ∃ xh : Vec4, xh = fderiv ℝ S.endMap4Inv p₁ X := ⟨_, rfl⟩
  obtain ⟨c_sc, hc_sc_def⟩ : ∃ c : ℝ, c = X_hat 0 / v₁_end 0 := ⟨_, rfl⟩
  obtain ⟨W_hat, hW_hat_def⟩ : ∃ wh : Vec4, wh = X_hat - c_sc • v₁_end := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁_def⟩ : ∃ u : Vec3, u = spatialProj4 W_hat := ⟨_, rfl⟩
  have hW_hat_0 : W_hat 0 = 0 := by
    rw [hW_hat_def, hc_sc_def]
    change X_hat 0 - (X_hat 0 / v₁_end 0) * v₁_end 0 = 0
    rw [div_mul_cancel₀ _ (ne_of_gt hv₁_pos), sub_self]
  have hW_hat_eq : W_hat = spacetimePoint4 0 u₁ := by
    rw [hu₁_def]
    have h := (spacetimePoint4_spatialProj4_e4 W_hat).symm
    rwa [hW_hat_0] at h
  have hfderiv_u₁ : fderiv ℝ S.endMap4 z₁ (spacetimePoint4 0 u₁) = X - c_sc • L₁ := by
    rw [← hW_hat_eq, hW_hat_def, map_sub, map_smul, hX_hat_def, hEnd_comp_inv₁, hz₁_def, hfv₁]
  have hsym₁ := (hg_lor p₁ hp₁_ext).isSymm
  have hp₁_z₁ : S.endMap4 z₁ = p₁ := by rw [hz₁_def, hp₁]
  have hfv₁_z₁ : fderiv ℝ S.endMap4 z₁ v₁_end = L₁ := by rwa [hz₁_def]
  have horth_u₁ : bilinForm4 (S.g_end z₁) v₁_end (spacetimePoint4 0 u₁) = 0 := by
    dsimp [g_end]
    rw [pullbackSym2_4_bilinForm4_eq hEnd_d₁, hp₁_z₁, hfv₁_z₁, hfderiv_u₁,
      bilinForm4_symm_of_isSymm hsym₁, bilinForm4_sub_left_qh,
      bilinForm4_smul_left_qh, hX_orth]
    change 0 - c_sc * quadForm4 (S.g p₁) L₁ = 0
    rw [hL₁_null, mul_zero, sub_zero]
  have hy₂_u₁ : @inner ℝ Vec3 _ y₂ u₁ = 0 := by
    obtain ⟨α_r, hα_r_def⟩ : ∃ a : ℝ, a = @inner ℝ Vec3 _ y₂ u₁ / R ^ 2 := ⟨_, rfl⟩
    let u_tan : Vec3 := u₁ - α_r • y₂
    have hutan_orth : @inner ℝ Vec3 _ y₂ u_tan = 0 := by
      dsimp [u_tan]; rw [hα_r_def, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hy₂]
      field_simp [ne_of_gt hR_pos]; ring
    have hsp_split : spacetimePoint4 0 u₁ =
        spacetimePoint4 0 u_tan + α_r • spacetimePoint4 0 y₂ := by
      ext μ; cases μ using Fin.cases with
      | zero => simp [spacetimePoint4]
      | succ i =>
        change u₁ i = (u₁ - α_r • y₂) i + α_r * y₂ i
        change u₁ i = u₁ i - α_r * y₂ i + α_r * y₂ i
        ring
    have horth_tan : bilinForm4 (S.g_end z₁) v₁_end (spacetimePoint4 0 u_tan) = 0 := by
      rw [hz₁_def]; exact horth₁ u_tan hutan_orth
    rw [hsp_split, bilinForm4_add_right_qh, horth_tan, zero_add,
      bilinForm4_smul_right_qh] at horth_u₁
    have hα0 : α_r = 0 := (mul_eq_zero.mp horth_u₁).resolve_right hpair_y₂_ne
    rw [hα_r_def] at hα0
    exact (div_eq_zero_iff.mp hα0).resolve_right (ne_of_gt (sq_pos_of_pos hR_pos))
  have hquad_u₁ : quadForm4 (S.g_end z₁) (spacetimePoint4 0 u₁) = 1 := by
    unfold quadForm4
    dsimp [g_end]
    rw [pullbackSym2_4_bilinForm4_eq hEnd_d₁, hp₁_z₁, hfderiv_u₁,
      bilinForm4_sub_left_qh, bilinForm4_smul_left_qh]
    have h1 : bilinForm4 (S.g p₁) X (X - c_sc • L₁) = 1 := by
      rw [bilinForm4_symm_of_isSymm hsym₁, bilinForm4_sub_left_qh,
        bilinForm4_smul_left_qh, bilinForm4_symm_of_isSymm hsym₁ L₁ X,
        hX_orth, mul_zero, sub_zero]
      exact hX_unit
    have h2 : bilinForm4 (S.g p₁) L₁ (X - c_sc • L₁) = 0 := by
      rw [bilinForm4_symm_of_isSymm hsym₁, bilinForm4_sub_left_qh,
        bilinForm4_smul_left_qh, hX_orth]
      change 0 - c_sc * quadForm4 (S.g p₁) L₁ = 0
      rw [hL₁_null, mul_zero, sub_zero]
    rw [h1, h2, mul_zero, sub_zero]
  have hdiff_qu₁ :
      |quadForm4 (S.g_end z₁) (spacetimePoint4 0 u₁) -
        quadForm4 minkowskiMat4 (spacetimePoint4 0 u₁)| ≤
      (9 / 2000 : ℝ) * ‖u₁‖ ^ 2 := by
    have h1 := bilinForm4_close_minkowski_diff_qh hclose₁
      (spacetimePoint4 0 u₁) (spacetimePoint4 0 u₁)
    have hsum_u₁ := sum_abs_spacetimePoint4_zero_le_qh u₁
    have hsum_nn : 0 ≤ ∑ ν : Fin 4, |(spacetimePoint4 0 u₁ : Vec4) ν| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsq_le :
        (∑ μ : Fin 4, |(spacetimePoint4 0 u₁ : Vec4) μ|) *
          (∑ ν : Fin 4, |(spacetimePoint4 0 u₁ : Vec4) ν|) ≤
        9 * ‖u₁‖ ^ 2 := by
      nlinarith [norm_nonneg u₁]
    unfold quadForm4
    exact h1.trans (by nlinarith)
  rw [hquad_u₁, minkowski_quad_spacetimePoint4_zero_qh] at hdiff_qu₁
  have hu₁_lo : (9 / 10 : ℝ) ≤ ‖u₁‖ := by
    have : (81 / 100 : ℝ) ≤ ‖u₁‖ ^ 2 := by linarith [(abs_le.mp hdiff_qu₁).2]
    nlinarith [norm_nonneg u₁]
  have hu₁_hi : ‖u₁‖ ≤ 11 / 10 := by
    have : ‖u₁‖ ^ 2 ≤ 121 / 100 := by linarith [(abs_le.mp hdiff_qu₁).1]
    nlinarith [norm_nonneg u₁]
  rw [hz₁_def] at hfderiv_u₁
  exact ⟨u₁, c_sc, hy₂_u₁, hu₁_lo, hu₁_hi, hfderiv_u₁.symm⟩

/-- Single-mode integral-absorbed second-variation contradiction along a sphere-to-sphere
future-directed null geodesic once `const_m = (b_m1 - b_m0) + R_m 1 < 0`. -/
lemma sphere_second_variation_mode_contradiction
    {R : ℝ} (hR : S.asympRadius ≤ R)
    {δ_r : ℝ} (hδ_r_pos : 0 < δ_r)
    {γ V_m : ℝ → Vec4} {R_m : ℝ → ℝ}
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ_r) (1 + δ_r)))
    (hγ_maps : MapsTo γ (Ioo (-δ_r) (1 + δ_r)) S.exteriorDomain)
    (hγ_geod : ∀ s ∈ Ioo (-δ_r) (1 + δ_r),
      covAccelVec4 S.g (γ s) (deriv γ s) (deriv (deriv γ) s) = 0)
    (hγ_null : ∀ s ∈ Ioo (-δ_r) (1 + δ_r), quadForm4 (S.g (γ s)) (deriv γ s) = 0)
    (hγ_fut : ∀ s ∈ Ioo (-δ_r) (1 + δ_r), 0 < dirDeriv4 S.ϑ (γ s) (deriv γ s))
    (hE_const : ∀ s ∈ Ioo (-δ_r) (1 + δ_r),
      bilinForm4 (S.g (γ s)) (basisVec4 0) (deriv γ s) =
        bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0))
    (hE0_ne : bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0) ≠ 0)
    {t₁ t₂ : ℝ} {y₁ y₂ u_a0 u_a1 : Vec3}
    (hc_m0_cd : ContDiff ℝ (⊤ : ℕ∞) (S.sphereEndCurve4 R t₁ 0 y₁ u_a0))
    (hy_m0 : ∀ τ : ℝ, ‖(R / Real.sqrt (R ^ 2 + τ ^ 2 * ‖u_a0‖ ^ 2)) • (y₁ + τ • u_a0)‖ = R)
    (hc_m0_0 : S.sphereEndCurve4 R t₁ 0 y₁ u_a0 0 = γ 0)
    (hdc_m0_0 : deriv (S.sphereEndCurve4 R t₁ 0 y₁ u_a0) 0 = V_m 0)
    (hc_m1_cd : ContDiff ℝ (⊤ : ℕ∞) (S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u_a1))
    (hy_m1 : ∀ τ : ℝ, ‖(R / Real.sqrt (R ^ 2 + τ ^ 2 * ‖u_a1‖ ^ 2)) • (y₂ + τ • u_a1)‖ = R)
    (hc_m1_0 : S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u_a1 0 = γ 1)
    (hdc_m1_0 : deriv (S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u_a1) 0 = V_m 1)
    (hV_m_sm : ContDiffOn ℝ (⊤ : ℕ∞) V_m (Ioo (-δ_r) (1 + δ_r)))
    (hV_m_orth : ∀ s ∈ Ioo (-δ_r) (1 + δ_r), bilinForm4 (S.g (γ s)) (V_m s) (deriv γ s) = 0)
    (hV_m_cov0 : ∀ s ∈ Ioo (-δ_r) (1 + δ_r),
      quadForm4 (S.g (γ s))
        (covDerivCurveVec4 S.g (γ s) (deriv γ s) (V_m s) (deriv V_m s)) = 0)
    (hR_m_sm : ContDiffOn ℝ (⊤ : ℕ∞) R_m (Ioo (-δ_r) (1 + δ_r)))
    (hR_m_0 : R_m 0 = 0)
    (hR_m_hd : ∀ s ∈ Ioo (-δ_r) (1 + δ_r),
      HasDerivAt R_m
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          S.g (γ s) α σ * riemann4 S.g (γ s) σ ρ μ ν *
            deriv γ s α * V_m s ρ * V_m s μ * deriv γ s ν) s)
    {b_m0 b_m1 const_m : ℝ}
    (hb_m0_def : b_m0 = bilinForm4 (S.g (γ 0))
      (covAccelVec4 S.g (γ 0)
        (deriv (S.sphereEndCurve4 R t₁ 0 y₁ u_a0) 0)
        (deriv (deriv (S.sphereEndCurve4 R t₁ 0 y₁ u_a0)) 0)) (deriv γ 0))
    (hb_m1_def : b_m1 = bilinForm4 (S.g (γ 1))
      (covAccelVec4 S.g (γ 1)
        (deriv (S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u_a1) 0)
        (deriv (deriv (S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u_a1)) 0)) (deriv γ 1))
    (hconst_def : const_m = (b_m1 - b_m0) + R_m 1)
    (hconst_neg : const_m < 0)
    {ε_adm : ℝ} (hε_adm : 0 < ε_adm)
    (hno_shorter :
      ¬ ∃ (t₁' t₂' : ℝ) (y₁' y₂' : Vec3) (c_adm : ℝ → Vec4),
        ‖y₁'‖ = R ∧ ‖y₂'‖ = R ∧ t₂' - t₁' < t₂ - t₁ ∧
        IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_adm ∧
        c_adm 0 = S.endMap4 (spacetimePoint4 t₁' y₁') ∧
        c_adm 1 = S.endMap4 (spacetimePoint4 t₂' y₂') ∧
        (∀ s ∈ Icc (0 : ℝ) 1, dist (c_adm s) (γ s) < ε_adm)) :
    False := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) S.exteriorDomain :=
    fun μ ν => S.vacuum.smooth μ ν
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun x hx => S.vacuum.lorentzian x hx
  have hγ'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Ioo (-δ_r) (1 + δ_r)) :=
    contDiffOn_deriv_vec4_qh isOpen_Ioo hγ_sm
  let c_m0 : ℝ → Vec4 := S.sphereEndCurve4 R t₁ 0 y₁ u_a0
  let c_m1 : ℝ → Vec4 := S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u_a1
  let W_raw : ℝ → Vec4 := fun s =>
    (1 - s) • deriv (deriv c_m0) 0 + s • deriv (deriv c_m1) 0
  let φ_target : ℝ → ℝ := fun s => b_m0 + s * const_m - R_m s
  let φ_raw : ℝ → ℝ := fun s =>
    bilinForm4 (S.g (γ s)) (covAccelVec4 S.g (γ s) (V_m s) (W_raw s)) (deriv γ s)
  obtain ⟨U_aux, hU_aux_def⟩ :
      ∃ u : Vec4, u = (1 / bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0)) • basisVec4 0 :=
    ⟨_, rfl⟩
  let W_m : ℝ → Vec4 := fun s => W_raw s + (φ_target s - φ_raw s) • U_aux
  have hW_raw_sm : ContDiffOn ℝ (⊤ : ℕ∞) W_raw (Ioo (-δ_r) (1 + δ_r)) := by
    refine contDiffOn_vec4_of_coords_qh fun μ => ?_
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun s => (1 - s) * deriv (deriv c_m0) 0 μ + s * deriv (deriv c_m1) 0 μ)
      (Ioo (-δ_r) (1 + δ_r))
    exact ((contDiffOn_const.sub contDiffOn_id).mul contDiffOn_const).add
      (contDiffOn_id.mul contDiffOn_const)
  have hchr_sm : ∀ σ α ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 S.g x σ α ν) S.exteriorDomain := by
    intro σ α ν
    exact contDiffOn_christoffel4 S.isOpen_exteriorDomain hg_sm (fun x hx => (hg_lor x hx).det_neg.ne) σ α ν
  have hφ_raw_sm : ContDiffOn ℝ (⊤ : ℕ∞) φ_raw (Ioo (-δ_r) (1 + δ_r)) := by
    dsimp [φ_raw, bilinForm4, covAccelVec4]
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have hg_c := (hg_sm μ ν).comp hγ_sm hγ_maps
    have hacc_μ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s => (WithLp.equiv 2 (Fin 4 → ℝ)).symm
          (fun σ => W_raw s σ + ∑ α : Fin 4, ∑ τ : Fin 4,
            christoffel4 S.g (γ s) σ α τ * V_m s α * V_m s τ) μ)
        (Ioo (-δ_r) (1 + δ_r)) := by
      have heq : (fun s => (WithLp.equiv 2 (Fin 4 → ℝ)).symm
          (fun σ => W_raw s σ + ∑ α : Fin 4, ∑ τ : Fin 4,
            christoffel4 S.g (γ s) σ α τ * V_m s α * V_m s τ) μ) =
        (fun s => W_raw s μ + ∑ α : Fin 4, ∑ τ : Fin 4,
            christoffel4 S.g (γ s) μ α τ * V_m s α * V_m s τ) := by
        funext s; exact withLp_symm_apply4_qh _ μ
      rw [heq]
      refine ((vec4CoordCLM μ).contDiff.comp_contDiffOn hW_raw_sm).add ?_
      refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun τ _ => ?_
      exact (((hchr_sm μ α τ).comp hγ_sm hγ_maps).mul
        ((vec4CoordCLM α).contDiff.comp_contDiffOn hV_m_sm)).mul
        ((vec4CoordCLM τ).contDiff.comp_contDiffOn hV_m_sm)
    exact (hg_c.mul hacc_μ).mul ((vec4CoordCLM ν).contDiff.comp_contDiffOn hγ'_sm)
  have hφ_target_sm : ContDiffOn ℝ (⊤ : ℕ∞) φ_target (Ioo (-δ_r) (1 + δ_r)) :=
    (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)).sub hR_m_sm
  have hW_m_sm : ContDiffOn ℝ (⊤ : ℕ∞) W_m (Ioo (-δ_r) (1 + δ_r)) := by
    refine contDiffOn_vec4_of_coords_qh fun μ => ?_
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun s => W_raw s μ + (φ_target s - φ_raw s) * U_aux μ)
      (Ioo (-δ_r) (1 + δ_r))
    exact ((vec4CoordCLM μ).contDiff.comp_contDiffOn hW_raw_sm).add
      ((hφ_target_sm.sub hφ_raw_sm).mul contDiffOn_const)
  have hW_m_0 : deriv (deriv c_m0) 0 = W_m 0 := by
    have hraw0 : W_raw 0 = deriv (deriv c_m0) 0 := by dsimp [W_raw]; simp
    have hφ0 : φ_target 0 - φ_raw 0 = 0 := by
      dsimp [φ_target, φ_raw]
      rw [zero_mul, add_zero, hR_m_0, sub_zero, hraw0, ← hdc_m0_0, ← hb_m0_def, sub_self]
    dsimp [W_m]; rw [hφ0, zero_smul, add_zero, hraw0]
  have hW_m_1 : deriv (deriv c_m1) 0 = W_m 1 := by
    have hraw1 : W_raw 1 = deriv (deriv c_m1) 0 := by dsimp [W_raw]; simp
    have hφ1 : φ_target 1 - φ_raw 1 = 0 := by
      dsimp [φ_target, φ_raw]
      rw [one_mul, hconst_def, hraw1, ← hdc_m1_0, ← hb_m1_def]
      ring
    dsimp [W_m]; rw [hφ1, zero_smul, add_zero, hraw1]
  have hφ_W_m : ∀ s ∈ Ioo (-δ_r) (1 + δ_r),
      bilinForm4 (S.g (γ s)) (covAccelVec4 S.g (γ s) (V_m s) (W_m s)) (deriv γ s) =
        φ_target s := by
    intro s hs
    have hcov_add : covAccelVec4 S.g (γ s) (V_m s) (W_m s) =
        covAccelVec4 S.g (γ s) (V_m s) (W_raw s) + (φ_target s - φ_raw s) • U_aux := by
      ext σ
      unfold covAccelVec4
      dsimp [W_m]
      ring
    rw [hcov_add, bilinForm4_add_left_qh, bilinForm4_smul_left_qh]
    have hU_one : bilinForm4 (S.g (γ s)) U_aux (deriv γ s) = 1 := by
      rw [hU_aux_def, bilinForm4_smul_left_qh, hE_const s hs]
      exact one_div_mul_cancel hE0_ne
    change φ_raw s + (φ_target s - φ_raw s) * bilinForm4 (S.g (γ s)) U_aux (deriv γ s) =
      φ_target s
    rw [hU_one]; ring
  have hd_jet :
      (∀ s ∈ Icc (0 : ℝ) 1,
        deriv (fun u => twoParamEnergy4 S.g γ V_m W_m c_m0 c_m1 u s) 0 = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        deriv (deriv (fun u => twoParamEnergy4 S.g γ V_m W_m c_m0 c_m1 u s)) 0 < 0) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have hs_ioo : s ∈ Ioo (-δ_r) (1 + δ_r) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd1 := (two_param_energy_derivs_at_zero4 S.isOpen_exteriorDomain hg_sm hg_lor
        hδ_r_pos hγ_sm hγ_maps hV_m_sm hW_m_sm hc_m0_cd.contDiffOn hc_m1_cd.contDiffOn
        hc_m0_0 hdc_m0_0 hW_m_0 hc_m1_0 hdc_m1_0 hW_m_1 hγ_geod hs_ioo).1
      have hev0 : (fun τ => bilinForm4 (S.g (γ τ)) (V_m τ) (deriv γ τ)) =ᶠ[𝓝 s]
          fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_ioo] with τ hτ
        exact hV_m_orth τ hτ
      rw [hd1, ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev0).deriv, mul_zero]
    · have hs_ioo : s ∈ Ioo (-δ_r) (1 + δ_r) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd2 := (two_param_energy_derivs_at_zero4 S.isOpen_exteriorDomain hg_sm hg_lor
        hδ_r_pos hγ_sm hγ_maps hV_m_sm hW_m_sm hc_m0_cd.contDiffOn hc_m1_cd.contDiffOn
        hc_m0_0 hdc_m0_0 hW_m_0 hc_m1_0 hdc_m1_0 hW_m_1 hγ_geod hs_ioo).2
      have hev_φ : (fun τ => bilinForm4 (S.g (γ τ))
          (covAccelVec4 S.g (γ τ) (V_m τ) (W_m τ)) (deriv γ τ)) =ᶠ[𝓝 s] φ_target := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_ioo] with τ hτ
        exact hφ_W_m τ hτ
      have hlin_hd : HasDerivAt (fun τ : ℝ => b_m0 + τ * const_m) const_m s := by
        simpa using ((hasDerivAt_id' s).mul_const const_m).const_add b_m0
      have hd_φ' : HasDerivAt φ_target
          (const_m - ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            S.g (γ s) α σ * riemann4 S.g (γ s) σ ρ μ ν *
              deriv γ s α * V_m s ρ * V_m s μ * deriv γ s ν) s :=
        hlin_hd.sub (hR_m_hd s hs_ioo)
      rw [hd2, (hd_φ'.congr_of_eventuallyEq hev_φ).deriv, hV_m_cov0 s hs_ioo]
      linarith
  obtain ⟨δ₁, hδ₁_pos, _, hcausal⟩ :=
    S.exists_causalIn4_of_twoParamVar_neg_jet4 hδ_r_pos hε_adm
      hγ_sm hγ_maps hV_m_sm hW_m_sm hc_m0_cd.contDiffOn hc_m1_cd.contDiffOn
      hc_m0_0 hc_m1_0
      (fun s hs => hγ_null s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun s hs => hγ_fut s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (Or.inr hd_jet)
  let u₀ : ℝ := δ₁ / 2
  have hu₀_mem : u₀ ∈ Ioo (0 : ℝ) δ₁ := ⟨half_pos hδ₁_pos, half_lt_self hδ₁_pos⟩
  obtain ⟨c_adm, hpiece_u₀, hc0_u₀, hc1_u₀, hdist_u₀⟩ := hcausal u₀ hu₀_mem
  dsimp [c_m0, c_m1, sphereEndCurve4] at hc0_u₀ hc1_u₀
  apply hno_shorter
  refine ⟨t₁ - (1 / 2 : ℝ) * 0 * u₀ ^ 2, t₂ - (1 / 2 : ℝ) * (1 / (10 * R)) * u₀ ^ 2,
    (R / Real.sqrt (R ^ 2 + u₀ ^ 2 * ‖u_a0‖ ^ 2)) • (y₁ + u₀ • u_a0),
    (R / Real.sqrt (R ^ 2 + u₀ ^ 2 * ‖u_a1‖ ^ 2)) • (y₂ + u₀ • u_a1), c_adm,
    hy_m0 u₀, hy_m1 u₀, ?_, hpiece_u₀, hc0_u₀, hc1_u₀, hdist_u₀⟩
  have : 0 < (1 / 2 : ℝ) * (1 / (10 * R)) * u₀ ^ 2 := by
    have : 0 < u₀ := hu₀_mem.1
    positivity
  linarith

/-- **Sphere-to-Sphere Flight-Time Minimality No-Go**:
in `(S.exteriorDomain, S.g)`, no smooth future-directed null geodesic `γ : [0, 1] → E` connecting
`S.endMap4 (t₁, y₁)` (`‖y₁‖ = R ≥ S.asympRadius`) to `S.endMap4 (t₂, y₂)` (`‖y₂‖ = R`) can
minimize coordinate flight time `t₂ - t₁` among future-causal curves between `S²_R` and `S²_R`. -/
theorem no_sphere_flight_time_minimizing_null_geodesic
    {R : ℝ} (hR : S.asympRadius ≤ R)
    {δ_γ : ℝ} (hδ_γ : 0 < δ_γ)
    {γ : ℝ → Vec4}
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Ioo (-δ_γ) (1 + δ_γ)))
    (hγ_maps : MapsTo γ (Ioo (-δ_γ) (1 + δ_γ)) S.exteriorDomain)
    (hγ_geod : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ),
      covAccelVec4 S.g (γ s) (deriv γ s) (deriv (deriv γ) s) = 0)
    (hγ_null : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ), quadForm4 (S.g (γ s)) (deriv γ s) = 0)
    (hγ_fut : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ), 0 < dirDeriv4 S.ϑ (γ s) (deriv γ s))
    {t₁ t₂ : ℝ} {y₁ y₂ : Vec3} (hy₁ : ‖y₁‖ = R) (hy₂ : ‖y₂‖ = R)
    (hγ0 : γ 0 = S.endMap4 (spacetimePoint4 t₁ y₁))
    (hγ1 : γ 1 = S.endMap4 (spacetimePoint4 t₂ y₂))
    {ε_adm : ℝ} (hε_adm : 0 < ε_adm)
    (hno_shorter :
      ¬ ∃ (t₁' t₂' : ℝ) (y₁' y₂' : Vec3) (c_adm : ℝ → Vec4),
        ‖y₁'‖ = R ∧ ‖y₂'‖ = R ∧ t₂' - t₁' < t₂ - t₁ ∧
        IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 1 c_adm ∧
        c_adm 0 = S.endMap4 (spacetimePoint4 t₁' y₁') ∧
        c_adm 1 = S.endMap4 (spacetimePoint4 t₂' y₂') ∧
        (∀ s ∈ Icc (0 : ℝ) 1, dist (c_adm s) (γ s) < ε_adm)) :
    False := by
  have hR_pos : 0 < R := lt_of_lt_of_le S.asympRadius_pos hR
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) S.exteriorDomain :=
    fun μ ν => S.vacuum.smooth μ ν
  have hg_lor : IsLorentzianMetric4 S.g S.exteriorDomain :=
    fun x hx => S.vacuum.lorentzian x hx
  have hU_end_open : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
  have hz₀_half : R / 2 < ‖spatialProj4 (spacetimePoint4 t₁ y₁)‖ := by
    rw [spatialProj4_spacetimePoint4_e4, hy₁]; linarith
  obtain ⟨hz₀_end, _, _, _⟩ := S.g_end_far_bounds hR hz₀_half
  have hEnd_d₀ : DifferentiableAt ℝ S.endMap4 (spacetimePoint4 t₁ y₁) :=
    contDiffOn_differentiableAt_qh hU_end_open S.contDiffOn_endMap4 hz₀_end
  have hγ'_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Ioo (-δ_γ) (1 + δ_γ)) :=
    contDiffOn_deriv_vec4_qh isOpen_Ioo hγ_sm
  have hγ'_par : ∀ s ∈ Ioo (-δ_γ) (1 + δ_γ),
      covDerivCurveVec4 S.g (γ s) (deriv γ s) (deriv γ s) (deriv (deriv γ) s) = 0 := by
    intro s hs; rw [covDerivCurveVec4_self_eq_covAccelVec4]; exact hγ_geod s hs
  obtain ⟨v₀_end, v₁_end, hfv₀, hv₀_pos, hv₀_null, hrad₀, hfv₁, hv₁_pos, hv₁_null, hrad₁⟩ :=
    S.sphere_geodesic_radial_in_out_signs hR hδ_γ hγ_sm hγ_maps hγ_geod hγ_null hγ_fut
      hy₁ hy₂ hγ0 hγ1
  obtain ⟨horth₀, horth₁⟩ :=
    S.sphere_minimizing_geodesic_endpoint_orth hR hδ_γ hγ_sm hγ_maps hγ_geod hγ_null hγ_fut
      hy₁ hy₂ hγ0 hγ1 hfv₀ hfv₁ hε_adm hno_shorter
  obtain ⟨u₁₀, u₂₀, hyu₁₀, hyu₂₀, hu₁₀_lo, hu₁₀_hi, hu₂₀_lo, hu₂₀_hi, hw₁₀_n, hw₂₀_n, hw₁₂₀⟩ :=
    S.exists_sphere_orthonormal_screen hR t₁ hy₁
  obtain ⟨w₁₀, hw₁₀_def⟩ :
      ∃ w : Vec4, w = fderiv ℝ S.endMap4 (spacetimePoint4 t₁ y₁) (spacetimePoint4 0 u₁₀) := ⟨_, rfl⟩
  obtain ⟨w₂₀, hw₂₀_def⟩ :
      ∃ w : Vec4, w = fderiv ℝ S.endMap4 (spacetimePoint4 t₁ y₁) (spacetimePoint4 0 u₂₀) := ⟨_, rfl⟩
  have hw₁₀_orth_L : bilinForm4 (S.g (γ 0)) w₁₀ (deriv γ 0) = 0 := by
    rw [hw₁₀_def, hγ0, ← hfv₀,
      bilinForm4_symm_of_isSymm (hg_lor _ (S.endMap4_maps_exterior hz₀_end)).isSymm,
      ← pullbackSym2_4_bilinForm4_eq hEnd_d₀]
    exact horth₀ u₁₀ hyu₁₀
  have hw₂₀_orth_L : bilinForm4 (S.g (γ 0)) w₂₀ (deriv γ 0) = 0 := by
    rw [hw₂₀_def, hγ0, ← hfv₀,
      bilinForm4_symm_of_isSymm (hg_lor _ (S.endMap4_maps_exterior hz₀_end)).isSymm,
      ← pullbackSym2_4_bilinForm4_eq hEnd_d₀]
    exact horth₀ u₂₀ hyu₂₀
  obtain ⟨δ_e1, e₁, hδ_e1_pos, ha_e1, hb_e1, he₁_sm_raw, he₁_0, he₁_par_raw⟩ :=
    exists_parallel_transport_along_curve4 S.isOpen_exteriorDomain hg_sm hg_lor
      (a := -δ_γ) (b := 1 + δ_γ) (by linarith) (by linarith) hγ_sm hγ_maps w₁₀
  obtain ⟨δ_e2, e₂, hδ_e2_pos, ha_e2, hb_e2, he₂_sm_raw, he₂_0, he₂_par_raw⟩ :=
    exists_parallel_transport_along_curve4 S.isOpen_exteriorDomain hg_sm hg_lor
      (a := -δ_γ) (b := 1 + δ_γ) (by linarith) (by linarith) hγ_sm hγ_maps w₂₀
  let δ_e : ℝ := min δ_e1 δ_e2
  have hδ_e_pos : 0 < δ_e := lt_min hδ_e1_pos hδ_e2_pos
  have hsub_e1 : Ioo (-δ_e) (1 + δ_e) ⊆ Ioo (-δ_e1) (1 + δ_e1) := fun _ hs =>
    ⟨by have : δ_e ≤ δ_e1 := min_le_left _ _; linarith [hs.1],
     by have : δ_e ≤ δ_e1 := min_le_left _ _; linarith [hs.2]⟩
  have hsub_e2 : Ioo (-δ_e) (1 + δ_e) ⊆ Ioo (-δ_e2) (1 + δ_e2) := fun _ hs =>
    ⟨by have : δ_e ≤ δ_e2 := min_le_right _ _; linarith [hs.1],
     by have : δ_e ≤ δ_e2 := min_le_right _ _; linarith [hs.2]⟩
  have hsub_γ : Ioo (-δ_e) (1 + δ_e) ⊆ Ioo (-δ_γ) (1 + δ_γ) := fun _ hs =>
    ⟨by have : δ_e ≤ δ_e1 := min_le_left _ _; linarith [hs.1],
     by have : δ_e ≤ δ_e1 := min_le_left _ _; linarith [hs.2]⟩
  have he₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) e₁ (Ioo (-δ_e) (1 + δ_e)) := he₁_sm_raw.mono hsub_e1
  have he₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) e₂ (Ioo (-δ_e) (1 + δ_e)) := he₂_sm_raw.mono hsub_e2
  have he₁_par : ∀ s ∈ Ioo (-δ_e) (1 + δ_e),
      covDerivCurveVec4 S.g (γ s) (deriv γ s) (e₁ s) (deriv e₁ s) = 0 :=
    fun s hs => he₁_par_raw s (hsub_e1 hs)
  have he₂_par : ∀ s ∈ Ioo (-δ_e) (1 + δ_e),
      covDerivCurveVec4 S.g (γ s) (deriv γ s) (e₂ s) (deriv e₂ s) = 0 :=
    fun s hs => he₂_par_raw s (hsub_e2 hs)
  have he_gram : ∀ s ∈ Ioo (-δ_e) (1 + δ_e),
      quadForm4 (S.g (γ s)) (e₁ s) = 1 ∧
      quadForm4 (S.g (γ s)) (e₂ s) = 1 ∧
      bilinForm4 (S.g (γ s)) (e₁ s) (e₂ s) = 0 ∧
      bilinForm4 (S.g (γ s)) (e₁ s) (deriv γ s) = 0 ∧
      bilinForm4 (S.g (γ s)) (e₂ s) (deriv γ s) = 0 := by
    intro s hs
    have h11 := parallel_transport_preserves_bilinForm4 S.isOpen_exteriorDomain hg_sm hg_lor
      hδ_e_pos (hγ_sm.mono hsub_γ) (hγ_maps.mono_left hsub_γ)
      he₁_sm he₁_sm he₁_par he₁_par hs
    have h22 := parallel_transport_preserves_bilinForm4 S.isOpen_exteriorDomain hg_sm hg_lor
      hδ_e_pos (hγ_sm.mono hsub_γ) (hγ_maps.mono_left hsub_γ)
      he₂_sm he₂_sm he₂_par he₂_par hs
    have h12 := parallel_transport_preserves_bilinForm4 S.isOpen_exteriorDomain hg_sm hg_lor
      hδ_e_pos (hγ_sm.mono hsub_γ) (hγ_maps.mono_left hsub_γ)
      he₁_sm he₂_sm he₁_par he₂_par hs
    have h1L := parallel_transport_preserves_bilinForm4 S.isOpen_exteriorDomain hg_sm hg_lor
      hδ_e_pos (hγ_sm.mono hsub_γ) (hγ_maps.mono_left hsub_γ)
      he₁_sm (hγ'_sm.mono hsub_γ) he₁_par (fun u hu => hγ'_par u (hsub_γ hu)) hs
    have h2L := parallel_transport_preserves_bilinForm4 S.isOpen_exteriorDomain hg_sm hg_lor
      hδ_e_pos (hγ_sm.mono hsub_γ) (hγ_maps.mono_left hsub_γ)
      he₂_sm (hγ'_sm.mono hsub_γ) he₂_par (fun u hu => hγ'_par u (hsub_γ hu)) hs
    rw [he₁_0, hw₁₀_def, hγ0] at h11
    rw [he₂_0, hw₂₀_def, hγ0] at h22
    rw [he₁_0, he₂_0, hw₁₀_def, hw₂₀_def, hγ0] at h12
    rw [he₁_0, hw₁₀_orth_L] at h1L
    rw [he₂_0, hw₂₀_orth_L] at h2L
    exact ⟨h11.trans hw₁₀_n, h22.trans hw₂₀_n, h12.trans hw₁₂₀, h1L, h2L⟩
  have h1_in_e : (1 : ℝ) ∈ Ioo (-δ_e) (1 + δ_e) := ⟨by linarith, by linarith⟩
  obtain ⟨u₁₁, c_sc1, hyu₁₁, hu₁₁_lo, hu₁₁_hi, he₁_proj1⟩ :=
    S.sphere_end_screen_projection hR t₂ hy₂ hγ1 hfv₁ hv₁_pos hv₁_null hrad₁.le horth₁
      (hγ_null 1 ⟨by linarith, by linarith⟩) (he_gram 1 h1_in_e).1 (he_gram 1 h1_in_e).2.2.2.1
  obtain ⟨u₂₁, c_sc2, hyu₂₁, hu₂₁_lo, hu₂₁_hi, he₂_proj1⟩ :=
    S.sphere_end_screen_projection hR t₂ hy₂ hγ1 hfv₁ hv₁_pos hv₁_null hrad₁.le horth₁
      (hγ_null 1 ⟨by linarith, by linarith⟩) (he_gram 1 h1_in_e).2.1 (he_gram 1 h1_in_e).2.2.2.2
  let V₁ : ℝ → Vec4 := fun s => e₁ s - (s * c_sc1) • deriv γ s
  let V₂ : ℝ → Vec4 := fun s => e₂ s - (s * c_sc2) • deriv γ s
  have hV_props : ∀ (e_m : ℝ → Vec4) (c_m : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) e_m (Ioo (-δ_e) (1 + δ_e)) →
      (∀ s ∈ Ioo (-δ_e) (1 + δ_e),
        covDerivCurveVec4 S.g (γ s) (deriv γ s) (e_m s) (deriv e_m s) = 0) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun s => e_m s - (s * c_m) • deriv γ s) (Ioo (-δ_e) (1 + δ_e)) ∧
      (∀ s ∈ Ioo (-δ_e) (1 + δ_e),
        quadForm4 (S.g (γ s))
          (covDerivCurveVec4 S.g (γ s) (deriv γ s)
            (e_m s - (s * c_m) • deriv γ s)
            (deriv (fun τ => e_m τ - (τ * c_m) • deriv γ τ) s)) = 0) := by
    intro e_m c_m he_m_sm he_m_par
    have hVm_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => e_m s - (s * c_m) • deriv γ s)
        (Ioo (-δ_e) (1 + δ_e)) := by
      refine contDiffOn_vec4_of_coords_qh fun μ => ?_
      change ContDiffOn ℝ (⊤ : ℕ∞) (fun s => e_m s μ - (s * c_m) * deriv γ s μ)
        (Ioo (-δ_e) (1 + δ_e))
      exact ((vec4CoordCLM μ).contDiff.comp_contDiffOn he_m_sm).sub
        ((contDiffOn_id.mul contDiffOn_const).mul
          ((vec4CoordCLM μ).contDiff.comp_contDiffOn (hγ'_sm.mono hsub_γ)))
    refine ⟨hVm_sm, ?_⟩
    intro s hs
    have he_d := (contDiffOn_differentiableAt_qh isOpen_Ioo he_m_sm hs).hasDerivAt
    have hL_d := (contDiffOn_differentiableAt_qh isOpen_Ioo (hγ'_sm.mono hsub_γ) hs).hasDerivAt
    have hsc_d : HasDerivAt (fun τ : ℝ => τ * c_m) c_m s := by
      simpa using (hasDerivAt_id s).mul_const c_m
    have hdV_eq : deriv (fun τ => e_m τ - (τ * c_m) • deriv γ τ) s =
        deriv e_m s - (c_m • deriv γ s + (s * c_m) • deriv (deriv γ) s) := by
      rw [vec4_hasDerivAt_iff_coords] at he_d hL_d
      have hVm_hd : HasDerivAt (fun τ => e_m τ - (τ * c_m) • deriv γ τ)
          (deriv e_m s - (c_m • deriv γ s + (s * c_m) • deriv (deriv γ) s)) s := by
        rw [vec4_hasDerivAt_iff_coords]
        intro μ
        change HasDerivAt (fun τ => e_m τ μ - (τ * c_m) * deriv γ τ μ)
          (deriv e_m s μ - (c_m * deriv γ s μ + (s * c_m) * deriv (deriv γ) s μ)) s
        exact (he_d μ).sub (hsc_d.mul (hL_d μ))
      exact hVm_hd.deriv
    have hcov_eq :
        covDerivCurveVec4 S.g (γ s) (deriv γ s)
          (e_m s - (s * c_m) • deriv γ s)
          (deriv (fun τ => e_m τ - (τ * c_m) • deriv γ τ) s) =
        (-c_m) • deriv γ s := by
      rw [hdV_eq]
      have hpe := he_m_par s hs
      have hpL := hγ'_par s (hsub_γ hs)
      ext σ
      have hpe_σ : covDerivCurveVec4 S.g (γ s) (deriv γ s) (e_m s) (deriv e_m s) σ = 0 := by
        rw [hpe]; rfl
      have hpL_σ : covDerivCurveVec4 S.g (γ s) (deriv γ s) (deriv γ s) (deriv (deriv γ) s) σ = 0 := by
        rw [hpL]; rfl
      unfold covDerivCurveVec4 at hpe_σ hpL_σ ⊢
      rw [withLp_symm_apply4_qh] at hpe_σ hpL_σ ⊢
      change (deriv e_m s σ - (c_m * deriv γ s σ + (s * c_m) * deriv (deriv γ) s σ)) +
          ∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ s) σ α ν * deriv γ s α * (e_m s ν - (s * c_m) * deriv γ s ν) =
        (-c_m) * deriv γ s σ
      have hsplit :
          (∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ s) σ α ν * deriv γ s α * (e_m s ν - (s * c_m) * deriv γ s ν)) =
          (∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ s) σ α ν * deriv γ s α * e_m s ν) -
          (s * c_m) * (∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ s) σ α ν * deriv γ s α * deriv γ s ν) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => by ring
      have hpL_mul : (s * c_m) *
          (deriv (deriv γ) s σ + ∑ α : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ s) σ α ν * deriv γ s α * deriv γ s ν) = 0 := by
        rw [hpL_σ, mul_zero]
      rw [hsplit]
      linarith
    rw [hcov_eq]
    unfold quadForm4
    rw [bilinForm4_smul_left_qh, bilinForm4_smul_right_qh]
    change (-c_m) * ((-c_m) * quadForm4 (S.g (γ s)) (deriv γ s)) = 0
    rw [hγ_null s (hsub_γ hs), mul_zero, mul_zero]
  obtain ⟨hV₁_sm, hV₁_cov_null⟩ := hV_props e₁ c_sc1 he₁_sm he₁_par
  obtain ⟨hV₂_sm, hV₂_cov_null⟩ := hV_props e₂ c_sc2 he₂_sm he₂_par
  let r_fn : (ℝ → Vec4) → ℝ → ℝ := fun V_m s =>
    ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      S.g (γ s) α σ * riemann4 S.g (γ s) σ ρ μ ν *
        deriv γ s α * V_m s ρ * V_m s μ * deriv γ s ν
  have hriem_sm : ∀ σ ρ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann4 S.g x σ ρ μ ν) S.exteriorDomain := by
    intro σ ρ μ ν
    exact contDiffOn_riemann4_qh S.isOpen_exteriorDomain hg_sm (fun x hx => (hg_lor x hx).det_neg.ne) σ ρ μ ν
  have hr₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) (r_fn V₁) (Ioo (-δ_e) (1 + δ_e)) := by
    dsimp [r_fn]
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun σ _ =>
      ContDiffOn.sum fun ρ _ => ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have hg_c := (hg_sm α σ).comp (hγ_sm.mono hsub_γ) (hγ_maps.mono_left hsub_γ)
    have hR_c := (hriem_sm σ ρ μ ν).comp (hγ_sm.mono hsub_γ) (hγ_maps.mono_left hsub_γ)
    have hLα := (vec4CoordCLM α).contDiff.comp_contDiffOn (hγ'_sm.mono hsub_γ)
    have hVρ := (vec4CoordCLM ρ).contDiff.comp_contDiffOn hV₁_sm
    have hVμ := (vec4CoordCLM μ).contDiff.comp_contDiffOn hV₁_sm
    have hLν := (vec4CoordCLM ν).contDiff.comp_contDiffOn (hγ'_sm.mono hsub_γ)
    exact ((((hg_c.mul hR_c).mul hLα).mul hVρ).mul hVμ).mul hLν
  have hr_trace_zero : ∀ s ∈ Ioo (-δ_e) (1 + δ_e), r_fn V₁ s + r_fn V₂ s = 0 := by
    intro s hs
    have hgs := hγ_maps (hsub_γ hs)
    have hsym_s := (hg_lor (γ s) hgs).isSymm
    obtain ⟨he1_n, he2_n, he12, he1L, he2L⟩ := he_gram s hs
    have hLs_null : quadForm4 (S.g (γ s)) (deriv γ s) = 0 := hγ_null s (hsub_γ hs)
    have hLs_ne : deriv γ s ≠ 0 := by
      intro h0
      have hpos := hγ_fut s (hsub_γ hs)
      rw [h0] at hpos; unfold dirDeriv4 at hpos; simp at hpos
    have hV1L : bilinForm4 (S.g (γ s)) (V₁ s) (deriv γ s) = 0 := by
      dsimp [V₁]; rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh, he1L]
      change 0 - (s * c_sc1) * quadForm4 (S.g (γ s)) (deriv γ s) = 0
      rw [hLs_null, mul_zero, sub_zero]
    have hV2L : bilinForm4 (S.g (γ s)) (V₂ s) (deriv γ s) = 0 := by
      dsimp [V₂]; rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh, he2L]
      change 0 - (s * c_sc2) * quadForm4 (S.g (γ s)) (deriv γ s) = 0
      rw [hLs_null, mul_zero, sub_zero]
    have hV1_n : quadForm4 (S.g (γ s)) (V₁ s) = 1 := by
      unfold quadForm4
      dsimp [V₁]
      rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
        bilinForm4_symm_of_isSymm hsym_s (deriv γ s), hV1L, mul_zero, sub_zero,
        bilinForm4_symm_of_isSymm hsym_s,
        bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
        bilinForm4_symm_of_isSymm hsym_s (deriv γ s), he1L, mul_zero, sub_zero]
      exact he1_n
    have hV2_n : quadForm4 (S.g (γ s)) (V₂ s) = 1 := by
      unfold quadForm4
      dsimp [V₂]
      rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
        bilinForm4_symm_of_isSymm hsym_s (deriv γ s), hV2L, mul_zero, sub_zero,
        bilinForm4_symm_of_isSymm hsym_s,
        bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
        bilinForm4_symm_of_isSymm hsym_s (deriv γ s), he2L, mul_zero, sub_zero]
      exact he2_n
    have hV12 : bilinForm4 (S.g (γ s)) (V₁ s) (V₂ s) = 0 := by
      rw [bilinForm4_symm_of_isSymm hsym_s]; dsimp [V₂]
      rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
        bilinForm4_symm_of_isSymm hsym_s (deriv γ s), hV1L, mul_zero, sub_zero,
        bilinForm4_symm_of_isSymm hsym_s]; dsimp [V₁]
      rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh,
        bilinForm4_symm_of_isSymm hsym_s (deriv γ s), he2L, mul_zero, sub_zero]
      exact he12
    exact vacuum_null_screen_riemann_trace_zero4 S.vacuum hgs hLs_ne hLs_null hV1_n hV2_n hV12 hV1L hV2L
  obtain ⟨δ_r, R₁_int, hδ_r_pos, ha_r, hb_r, hR₁_sm, hR₁_0, hR₁_hd⟩ :=
    exists_smooth_antideriv_unit4 (a := -δ_e) (b := 1 + δ_e) (by linarith) (by linarith) hr₁_sm
  let R₂_int : ℝ → ℝ := fun s => -R₁_int s
  have hsub_r_e : Ioo (-δ_r) (1 + δ_r) ⊆ Ioo (-δ_e) (1 + δ_e) := fun _ hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub_r_γ : Ioo (-δ_r) (1 + δ_r) ⊆ Ioo (-δ_γ) (1 + δ_γ) := hsub_r_e.trans hsub_γ
  have hE_const : ∀ s ∈ Ioo (-δ_r) (1 + δ_r),
      bilinForm4 (S.g (γ s)) (basisVec4 0) (deriv γ s) =
        bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0) := by
    intro s hs
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ_γ) (1 + δ_γ) := ⟨by linarith, by linarith⟩
    have hs_γ := hsub_r_γ hs
    let E_fn : ℝ → ℝ := fun u => bilinForm4 (S.g (γ u)) (deriv γ u) (basisVec4 0)
    have hEd : ∀ u ∈ Ioo (-δ_γ) (1 + δ_γ), HasDerivAt E_fn 0 u := fun u hu =>
      S.hasDerivAt_killing_energy_zero_along_geodesic
        (hγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hu)) (hγ_maps hu) (hγ_geod u hu)
    have hsub : Icc (min 0 s) (max 0 s) ⊆ Ioo (-δ_γ) (1 + δ_γ) := fun u hu =>
      ⟨lt_of_lt_of_le (lt_min h0_mem.1 hs_γ.1) hu.1,
        lt_of_le_of_lt hu.2 (max_lt h0_mem.2 hs_γ.2)⟩
    have hmvt := (convex_Icc (min 0 s) (max 0 s)).norm_image_sub_le_of_norm_deriv_le
      (C := 0)
      (fun u hu => (hEd u (hsub hu)).differentiableAt)
      (fun u hu => by rw [(hEd u (hsub hu)).deriv, norm_zero])
      ⟨min_le_left 0 s, le_max_left 0 s⟩
      ⟨min_le_right 0 s, le_max_right 0 s⟩
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmvt
    rw [bilinForm4_symm_of_isSymm (hg_lor (γ s) (hγ_maps hs_γ)).isSymm (basisVec4 0) (deriv γ s),
        bilinForm4_symm_of_isSymm (hg_lor (γ 0) (hγ_maps h0_mem)).isSymm (basisVec4 0) (deriv γ 0)]
    exact hmvt
  have hE0_ne : bilinForm4 (S.g (γ 0)) (basisVec4 0) (deriv γ 0) ≠ 0 := by
    have hneg := (S.g_end_future_null_vel_zero_pos hR hz₀_half
      (by rw [← hγ0, hfv₀]; exact hγ_null 0 ⟨by linarith, by linarith⟩)
      (by rw [← hγ0, hfv₀]; exact hγ_fut 0 ⟨by linarith, by linarith⟩)).2.2.2
    rw [← hγ0, hfv₀] at hneg
    exact ne_of_lt hneg
  have hsc₁₀ := S.sphere_curve_covAccel_bounds hR t₁ hy₁ hyu₁₀ hu₁₀_lo hu₁₀_hi
  have hsc₁₁ := S.sphere_curve_covAccel_bounds hR t₂ hy₂ hyu₁₁ hu₁₁_lo hu₁₁_hi
  have hsc₂₀ := S.sphere_curve_covAccel_bounds hR t₁ hy₁ hyu₂₀ hu₂₀_lo hu₂₀_hi
  have hsc₂₁ := S.sphere_curve_covAccel_bounds hR t₂ hy₂ hyu₂₁ hu₂₁_lo hu₂₁_hi
  obtain ⟨b₁₀, hb₁₀_def⟩ : ∃ b : ℝ, b = bilinForm4 (S.g (γ 0))
    (covAccelVec4 S.g (γ 0)
      (deriv (S.sphereEndCurve4 R t₁ 0 y₁ u₁₀) 0)
      (deriv (deriv (S.sphereEndCurve4 R t₁ 0 y₁ u₁₀)) 0)) (deriv γ 0) := ⟨_, rfl⟩
  obtain ⟨b₁₁, hb₁₁_def⟩ : ∃ b : ℝ, b = bilinForm4 (S.g (γ 1))
    (covAccelVec4 S.g (γ 1)
      (deriv (S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u₁₁) 0)
      (deriv (deriv (S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u₁₁)) 0)) (deriv γ 1) := ⟨_, rfl⟩
  obtain ⟨b₂₀, hb₂₀_def⟩ : ∃ b : ℝ, b = bilinForm4 (S.g (γ 0))
    (covAccelVec4 S.g (γ 0)
      (deriv (S.sphereEndCurve4 R t₁ 0 y₁ u₂₀) 0)
      (deriv (deriv (S.sphereEndCurve4 R t₁ 0 y₁ u₂₀)) 0)) (deriv γ 0) := ⟨_, rfl⟩
  obtain ⟨b₂₁, hb₂₁_def⟩ : ∃ b : ℝ, b = bilinForm4 (S.g (γ 1))
    (covAccelVec4 S.g (γ 1)
      (deriv (S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u₂₁) 0)
      (deriv (deriv (S.sphereEndCurve4 R t₂ (1 / (10 * R)) y₂ u₂₁)) 0)) (deriv γ 1) := ⟨_, rfl⟩
  have hb₁₀_pos : 0 < b₁₀ := by
    rw [hb₁₀_def, hγ0, ← hfv₀]; exact (hsc₁₀.2 hv₀_pos hv₀_null horth₀).1 hrad₀.le
  have hb₁₁_neg : b₁₁ < 0 := by
    rw [hb₁₁_def, hγ1, ← hfv₁]; exact (hsc₁₁.2 hv₁_pos hv₁_null horth₁).2 hrad₁.le
  have hb₂₀_pos : 0 < b₂₀ := by
    rw [hb₂₀_def, hγ0, ← hfv₀]; exact (hsc₂₀.2 hv₀_pos hv₀_null horth₀).1 hrad₀.le
  have hb₂₁_neg : b₂₁ < 0 := by
    rw [hb₂₁_def, hγ1, ← hfv₁]; exact (hsc₂₁.2 hv₁_pos hv₁_null horth₁).2 hrad₁.le
  let const₁ : ℝ := (b₁₁ - b₁₀) + R₁_int 1
  let const₂ : ℝ := (b₂₁ - b₂₀) + R₂_int 1
  have hconst_sum_neg : const₁ + const₂ < 0 := by
    dsimp [const₁, const₂, R₂_int]; linarith
  have hconst_or : const₁ < 0 ∨ const₂ < 0 := by
    by_cases h1 : const₁ < 0
    · exact Or.inl h1
    · exact Or.inr (by have := not_lt.mp h1; linarith)
  rcases hconst_or with hc1_neg | hc2_neg
  · exact S.sphere_second_variation_mode_contradiction (V_m := V₁) (R_m := R₁_int) hR hδ_r_pos
      (hγ_sm.mono hsub_r_γ) (hγ_maps.mono_left hsub_r_γ)
      (fun s hs => hγ_geod s (hsub_r_γ hs))
      (fun s hs => hγ_null s (hsub_r_γ hs))
      (fun s hs => hγ_fut s (hsub_r_γ hs))
      hE_const hE0_ne
      (hsc₁₀.1 0).1 (hsc₁₀.1 0).2.1
      (by rw [(hsc₁₀.1 0).2.2.1, hγ0])
      (by rw [(hsc₁₀.1 0).2.2.2]; change _ = e₁ 0 - ((0 : ℝ) * c_sc1) • deriv γ 0; rw [zero_mul, zero_smul, sub_zero, he₁_0, hw₁₀_def])
      (hsc₁₁.1 (1 / (10 * R))).1 (hsc₁₁.1 (1 / (10 * R))).2.1
      (by rw [(hsc₁₁.1 (1 / (10 * R))).2.2.1, hγ1])
      (by rw [(hsc₁₁.1 (1 / (10 * R))).2.2.2]; change _ = e₁ 1 - ((1 : ℝ) * c_sc1) • deriv γ 1; rw [one_mul, he₁_proj1])
      (hV₁_sm.mono hsub_r_e)
      (fun s hs => by
        change bilinForm4 (S.g (γ s)) (e₁ s - (s * c_sc1) • deriv γ s) (deriv γ s) = 0
        rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh, (he_gram s (hsub_r_e hs)).2.2.2.1]
        change 0 - (s * c_sc1) * quadForm4 (S.g (γ s)) (deriv γ s) = 0
        rw [hγ_null s (hsub_r_γ hs), mul_zero, sub_zero])
      (fun s hs => hV₁_cov_null s (hsub_r_e hs))
      hR₁_sm hR₁_0 hR₁_hd hb₁₀_def hb₁₁_def rfl hc1_neg hε_adm hno_shorter
  · exact S.sphere_second_variation_mode_contradiction (V_m := V₂) (R_m := R₂_int) hR hδ_r_pos
      (hγ_sm.mono hsub_r_γ) (hγ_maps.mono_left hsub_r_γ)
      (fun s hs => hγ_geod s (hsub_r_γ hs))
      (fun s hs => hγ_null s (hsub_r_γ hs))
      (fun s hs => hγ_fut s (hsub_r_γ hs))
      hE_const hE0_ne
      (hsc₂₀.1 0).1 (hsc₂₀.1 0).2.1
      (by rw [(hsc₂₀.1 0).2.2.1, hγ0])
      (by rw [(hsc₂₀.1 0).2.2.2]; change _ = e₂ 0 - ((0 : ℝ) * c_sc2) • deriv γ 0; rw [zero_mul, zero_smul, sub_zero, he₂_0, hw₂₀_def])
      (hsc₂₁.1 (1 / (10 * R))).1 (hsc₂₁.1 (1 / (10 * R))).2.1
      (by rw [(hsc₂₁.1 (1 / (10 * R))).2.2.1, hγ1])
      (by rw [(hsc₂₁.1 (1 / (10 * R))).2.2.2]; change _ = e₂ 1 - ((1 : ℝ) * c_sc2) • deriv γ 1; rw [one_mul, he₂_proj1])
      (hV₂_sm.mono hsub_r_e)
      (fun s hs => by
        change bilinForm4 (S.g (γ s)) (e₂ s - (s * c_sc2) • deriv γ s) (deriv γ s) = 0
        rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh, (he_gram s (hsub_r_e hs)).2.2.2.2]
        change 0 - (s * c_sc2) * quadForm4 (S.g (γ s)) (deriv γ s) = 0
        rw [hγ_null s (hsub_r_γ hs), mul_zero, sub_zero])
      (fun s hs => hV₂_cov_null s (hsub_r_e hs))
      hR₁_sm.neg (by change -R₁_int 0 = 0; rw [hR₁_0, neg_zero])
      (fun s hs => by
        have htr := hr_trace_zero s (hsub_r_e hs)
        have heq_r2 : -r_fn V₁ s = r_fn V₂ s := by linarith
        exact (hR₁_hd s hs).neg.congr_deriv heq_r2)
      hb₂₀_def hb₂₁_def rfl hc2_neg hε_adm hno_shorter

end SmoothStationaryVacuumDOC4

end TruthMines.Results.StationaryKillingPrehorizonExclusion
