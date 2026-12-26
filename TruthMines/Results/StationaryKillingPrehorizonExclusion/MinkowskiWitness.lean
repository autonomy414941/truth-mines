/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StationaryKillingPrehorizonExclusion.CoreCausalityBridge

/-!
# Global 4D Minkowski Satisfiability Witness for `SmoothStationaryVacuumDOC4`

Constructs global 4D Minkowski space `(ℝ × ℝ³, η = diag(-1, 1, 1, 1), T = ∂₀, ϑ(x) = x₀)` as an
explicit inhabitant of `SmoothStationaryVacuumDOC4`, machine-checking non-vacuity and joint
satisfiability of all geometric, asymptotic-flatness, global-hyperbolicity, and
domain-of-outer-communications fields in `Statement.lean`.
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix Set
open scoped ContDiff
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion

/-- Constant 4D Minkowski metric field `x ↦ diag(-1, 1, 1, 1)` on `ℝ⁴`. -/
def minkowskiG4 : Sym2Field4 :=
  fun _ => minkowskiMat4

/-- Canonical global time coordinate `ϑ(x) = x₀` on 4D Minkowski space. -/
def minkowskiTheta4 (x : Vec4) : ℝ :=
  vec4CoordCLM 0 x

private lemma basisVec4_apply (μ ν : Fin 4) :
    (basisVec4 μ : Vec4) ν = if ν = μ then 1 else 0 := by
  change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = μ then 1 else 0
  simp [Pi.single_apply]

private lemma stationaryCylinder4_univ :
    stationaryCylinder4 (univ : Set Vec3) = univ := by
  ext x
  simp [stationaryCylinder4]

private lemma isOpen_stationaryCylinder4_univ :
    IsOpen (stationaryCylinder4 (univ : Set Vec3)) := by
  rw [stationaryCylinder4_univ]
  exact isOpen_univ

private lemma quadForm4_minkowskiMat4 (v : Vec4) :
    quadForm4 minkowskiMat4 v = -(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
  unfold quadForm4 bilinForm4 minkowskiMat4
  simp [Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

private lemma vec4_norm_sq_eq_coords (v : Vec4) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

private lemma vec3_norm_sq_eq_coords (u : Vec3) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma minkowskiMat4_self_mul : minkowskiMat4 * minkowskiMat4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiMat4, Matrix.mul_apply, Matrix.diagonal_apply]

private lemma minkowskiMat4_inv_eq_self : minkowskiMat4⁻¹ = minkowskiMat4 :=
  Matrix.inv_eq_right_inv minkowskiMat4_self_mul

private lemma isLorentzianMatrix4_minkowskiMat4 : IsLorentzianMatrix4 minkowskiMat4 := by
  refine ⟨Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · rw [minkowskiMat4, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  · refine ⟨basisVec4 0, ?_⟩
    rw [quadForm4_minkowskiMat4]
    simp only [basisVec4_apply, Fin.isValue]
    norm_num
  · refine ⟨basisVec4 1, basisVec4 2, basisVec4 3, ?_⟩
    intro c₁ c₂ c₃ hor
    let w : Vec4 := c₁ • basisVec4 1 + c₂ • basisVec4 2 + c₃ • basisVec4 3
    change 0 < quadForm4 minkowskiMat4 w
    have hw0 : w 0 = 0 := by
      change c₁ * (basisVec4 1 : Vec4) 0 + c₂ * (basisVec4 2 : Vec4) 0 +
        c₃ * (basisVec4 3 : Vec4) 0 = 0
      simp [basisVec4_apply]
    have hw1 : w 1 = c₁ := by
      change c₁ * (basisVec4 1 : Vec4) 1 + c₂ * (basisVec4 2 : Vec4) 1 +
        c₃ * (basisVec4 3 : Vec4) 1 = c₁
      simp [basisVec4_apply]
    have hw2 : w 2 = c₂ := by
      change c₁ * (basisVec4 1 : Vec4) 2 + c₂ * (basisVec4 2 : Vec4) 2 +
        c₃ * (basisVec4 3 : Vec4) 2 = c₂
      simp [basisVec4_apply]
    have hw3 : w 3 = c₃ := by
      change c₁ * (basisVec4 1 : Vec4) 3 + c₂ * (basisVec4 2 : Vec4) 3 +
        c₃ * (basisVec4 3 : Vec4) 3 = c₃
      simp [basisVec4_apply]
    rw [quadForm4_minkowskiMat4, hw0, hw1, hw2, hw3]
    rcases hor with h1 | h2 | h3
    · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg c₂, sq_nonneg c₃]
    · have := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg c₁, sq_nonneg c₃]
    · have := sq_pos_of_ne_zero h3; nlinarith [sq_nonneg c₁, sq_nonneg c₂]

private lemma minkowskiG4_smooth :
    ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => minkowskiG4 x μ ν) (stationaryCylinder4 univ) :=
  fun _ _ => contDiffOn_const

private lemma minkowskiG4_lorentzian :
    IsLorentzianMetric4 minkowskiG4 (stationaryCylinder4 univ) :=
  fun _ _ => isLorentzianMatrix4_minkowskiMat4

private lemma pderiv4_const_zero (μ : Fin 4) (c : ℝ) (x : Vec4) :
    pderiv4 μ (fun _ => c) x = 0 := by
  unfold pderiv4
  rw [fderiv_const_apply]
  simp

private lemma christoffel4_minkowskiG4 (x : Vec4) (σ μ ν : Fin 4) :
    christoffel4 minkowskiG4 x σ μ ν = 0 := by
  unfold christoffel4 TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel minkowskiG4
  simp [pderiv4_const_zero]

private lemma riemann4_minkowskiG4 (x : Vec4) (σ ρ μ ν : Fin 4) :
    riemann4 minkowskiG4 x σ ρ μ ν = 0 := by
  unfold riemann4 TruthMines.Core.Geometry.Lorentzian.Coordinate.riemann
  simp_rw [christoffel4_minkowskiG4]
  simp [pderiv4_const_zero]

private lemma ricci4_minkowskiG4 (x : Vec4) (μ ν : Fin 4) :
    ricci4 minkowskiG4 x μ ν = 0 := by
  unfold ricci4 TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci
  simp [riemann4_minkowskiG4]

private lemma satisfiesEinsteinVacuum4_minkowskiG4 :
    SatisfiesEinsteinVacuum4 minkowskiG4 (stationaryCylinder4 univ) :=
  ⟨isOpen_stationaryCylinder4_univ, minkowskiG4_smooth, minkowskiG4_lorentzian,
    fun x _ μ ν => ricci4_minkowskiG4 x μ ν⟩

private lemma isKillingField4_minkowskiG4 :
    IsKillingField4 stationaryVec4 minkowskiG4 (stationaryCylinder4 univ) := by
  intro x _ μ ν
  unfold lieDerivMetric4 minkowskiG4 stationaryVec4
  simp [pderiv4_const_zero]

private lemma minkowskiTheta4_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) minkowskiTheta4 (stationaryCylinder4 univ) :=
  (vec4CoordCLM 0).contDiff.contDiffOn

private lemma stationaryEndMap4_zero_id_eq :
    stationaryEndMap4 (fun _ => 0) id = id := by
  set_option backward.isDefEq.respectTransparency false in
  funext x
  set_option backward.isDefEq.respectTransparency false in
  ext μ
  unfold stationaryEndMap4 spacetimePoint4 spatialProj4
  set_option backward.isDefEq.respectTransparency false in
  change (Fin.cases (x 0 + 0) (fun i : Fin 3 => x i.succ) : Fin 4 → ℝ) μ = x μ
  fin_cases μ
  · simp
  · rfl
  · rfl
  · rfl

private lemma jacobianMat4_id_eq_one (x : Vec4) :
    jacobianMat4 id x = 1 := by
  ext m a
  unfold jacobianMat4 pderiv4
  have hfn : (fun z : Vec4 => (id z).ofLp m) = fun z : Vec4 => vec4CoordCLM m z := rfl
  rw [hfn, (vec4CoordCLM m).fderiv]
  change (basisVec4 a : Vec4) m = (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
  rw [basisVec4_apply, Matrix.one_apply]

private lemma pullbackSym2_4_zero_id_minkowskiG4 :
    pullbackSym2_4 (stationaryEndMap4 (fun _ => 0) id) minkowskiG4 = minkowskiG4 := by
  rw [stationaryEndMap4_zero_id_eq]
  funext x
  unfold pullbackSym2_4 minkowskiG4
  rw [jacobianMat4_id_eq_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma pderiv4_minkowskiTheta4 (μ : Fin 4) (x : Vec4) :
    pderiv4 μ minkowskiTheta4 x = if μ = 0 then 1 else 0 := by
  unfold pderiv4 minkowskiTheta4
  rw [(vec4CoordCLM 0).fderiv]
  change (basisVec4 μ : Vec4) 0 = if μ = 0 then 1 else 0
  rw [basisVec4_apply]
  by_cases hμ : μ = 0
  · subst hμ; simp
  · have h0 : (0 : Fin 4) ≠ μ := Ne.symm hμ
    simp [hμ, h0]

private lemma dirDeriv4_minkowskiTheta4 (x v : Vec4) :
    dirDeriv4 minkowskiTheta4 x v = v 0 := by
  unfold dirDeriv4
  simp_rw [pderiv4_minkowskiTheta4]
  simp

private lemma gradNormSq4_minkowskiTheta4 (x : Vec4) :
    gradNormSq4 minkowskiG4 minkowskiTheta4 x = -1 := by
  unfold gradNormSq4 minkowskiG4
  simp_rw [minkowskiMat4_inv_eq_self, pderiv4_minkowskiTheta4]
  simp [minkowskiMat4, Matrix.diagonal_apply]

private lemma minkowskiTheta4_timelike :
    ∀ x ∈ stationaryCylinder4 univ, gradNormSq4 minkowskiG4 minkowskiTheta4 x < 0 := by
  intro x _
  rw [gradNormSq4_minkowskiTheta4]
  norm_num

private lemma minkowski_cone_bound_univ (y : Vec4) (_ : y ∈ (univ : Set Vec4)) (v : Vec4)
    (hq : quadForm4 (minkowskiG4 y) v ≤ 0)
    (hd : 0 ≤ dirDeriv4 minkowskiTheta4 y v) :
    (1 / 2 : ℝ) * ‖v‖ ≤ dirDeriv4 minkowskiTheta4 y v := by
  rw [dirDeriv4_minkowskiTheta4] at hd ⊢
  change quadForm4 minkowskiMat4 v ≤ 0 at hq
  rw [quadForm4_minkowskiMat4] at hq
  have hnorm_sq : ‖v‖ ^ 2 ≤ (2 * v 0) ^ 2 := by
    rw [vec4_norm_sq_eq_coords]
    nlinarith [sq_nonneg (v 0)]
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rw [Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (by linarith)] at hsqrt
  linarith

private lemma minkowski_norm_sub_le_two_time_diff {p z : Vec4}
    (hpz : CausalIn4 minkowskiG4 minkowskiTheta4 (stationaryCylinder4 univ) p z) :
    ‖z - p‖ ≤ 2 * (z 0 - p 0) := by
  have hrel := hpz.2.2
  clear hpz
  induction hrel with
  | refl => simp
  | @tail u w _ huw ih =>
    rcases huw with ⟨a, b, c, hpc, hca, hcb⟩
    have hstep := norm_sub_le_temporal_on_ball isOpen_stationaryCylinder4_univ
      minkowskiTheta4_smooth (c₀ := (1 / 2 : ℝ)) (by norm_num)
      minkowski_cone_bound_univ hpc ⟨le_of_lt hpc.1, le_rfl⟩ (fun _ _ => mem_univ _)
    rw [hca, hcb] at hstep
    have hstep' : ‖w - u‖ ≤ (1 / 2 : ℝ)⁻¹ * (w 0 - u 0) := by
      simpa [minkowskiTheta4, vec4CoordCLM] using hstep
    have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hinv] at hstep'
    have htri : ‖w - p‖ ≤ ‖w - u‖ + ‖u - p‖ := by
      simpa [dist_eq_norm] using dist_triangle w u p
    linarith

private lemma minkowski_causalDiamond4_isCompact
    (p : Vec4) (hp : p ∈ stationaryCylinder4 univ)
    (q : Vec4) (hq : q ∈ stationaryCylinder4 univ) :
    IsCompact (causalDiamond4 minkowskiG4 minkowskiTheta4 (stationaryCylinder4 univ) p q) := by
  refine isCompact_causalDiamond4_of_precompact
    isOpen_stationaryCylinder4_univ minkowskiG4_smooth minkowskiG4_lorentzian
    minkowskiTheta4_smooth minkowskiTheta4_timelike
    (fun x _ y _ => ?_) p hp q hq
  let rad : ℝ := max 0 (2 * (y 0 - x 0))
  refine ⟨Metric.closedBall x rad, isCompact_closedBall x rad, ?_, ?_⟩
  · rw [stationaryCylinder4_univ]; exact subset_univ _
  · intro z ⟨_, hxz, hzy⟩
    have hnorm := minkowski_norm_sub_le_two_time_diff hxz
    have htime := temporal_le_of_causalIn4 isOpen_stationaryCylinder4_univ
      minkowskiTheta4_smooth hzy
    have htime' : z 0 ≤ y 0 := by simpa [minkowskiTheta4, vec4CoordCLM] using htime
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hbd : 2 * (z 0 - x 0) ≤ rad :=
      le_trans (by linarith) (le_max_right 0 (2 * (y 0 - x 0)))
    exact le_trans hnorm hbd

private lemma causalIn4_minkowski_of_segment {x y : Vec4}
    (ht : 0 < y 0 - x 0)
    (hsp : ‖spatialProj4 (y - x)‖ ^ 2 ≤ (y 0 - x 0) ^ 2) :
    CausalIn4 minkowskiG4 minkowskiTheta4 (stationaryCylinder4 univ) x y := by
  have hxE : x ∈ stationaryCylinder4 (univ : Set Vec3) := by simp [stationaryCylinder4]
  have hyE : y ∈ stationaryCylinder4 (univ : Set Vec3) := by simp [stationaryCylinder4]
  refine ⟨hxE, hyE, Relation.ReflTransGen.single ⟨0, 1, fun s => x + s • (y - x), ?_, ?_, ?_⟩⟩
  · refine ⟨zero_lt_one, fun _ _ => by simp [stationaryCylinder4], ?_, ?_⟩
    · intro s _
      exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    · intro s _
      have hd : HasDerivAt (fun u : ℝ => x + u • (y - x)) (y - x) s := by
        simpa [one_smul] using ((hasDerivAt_id s).smul_const (y - x)).const_add x
      rw [hd.deriv]
      have hsp_coords :
          ((y - x) 1) ^ 2 + ((y - x) 2) ^ 2 + ((y - x) 3) ^ 2 = ‖spatialProj4 (y - x)‖ ^ 2 := by
        rw [vec3_norm_sq_eq_coords]
        rfl
      have hyx0 : (y - x) 0 = y 0 - x 0 := rfl
      refine ⟨?_, ?_⟩
      · change quadForm4 minkowskiMat4 (y - x) ≤ 0
        rw [quadForm4_minkowskiMat4, hyx0]
        linarith [hsp_coords, hsp]
      · rw [dirDeriv4_minkowskiTheta4, hyx0]
        exact ht
  · simp
  · simp

private lemma spatialProj4_spacetimePoint4_eq (t : ℝ) (q : Vec3) :
    spatialProj4 (spacetimePoint4 t q) = q := by
  ext i
  rfl

private lemma spacetimePoint4_zero_coord (t : ℝ) (q : Vec3) :
    (spacetimePoint4 t q) 0 = t := rfl

private lemma spatialProj4_sub_eq (x y : Vec4) :
    spatialProj4 (x - y) = spatialProj4 x - spatialProj4 y := by
  ext i
  rfl

/-- Explicit global 4D Minkowski satisfiability theorem certifying non-vacuity of
`SmoothStationaryVacuumDOC4`. -/
theorem minkowskiSmoothStationaryVacuumDOC4_nonempty :
    Nonempty SmoothStationaryVacuumDOC4 := by
  refine ⟨{
    Q := univ
    Q_open := isOpen_univ
    g := minkowskiG4
    vacuum := satisfiesEinsteinVacuum4_minkowskiG4
    killing_T := isKillingField4_minkowskiG4
    R_end := 1
    R_end_pos := zero_lt_one
    Q_end := exteriorBall3 1
    Q_end_open := isOpen_lt continuous_const continuous_norm
    Q_end_sub_Q := subset_univ _
    Φ_end := id
    Φ_end_inv := id
    τ_end := fun _ => 0
    Φ_end_smooth := contDiffOn_id
    Φ_end_inv_smooth := contDiffOn_id
    τ_end_smooth := contDiffOn_const
    Φ_end_maps := mapsTo_id _
    Φ_end_inv_maps := mapsTo_id _
    Φ_end_left_inv := fun _ _ => rfl
    Φ_end_right_inv := fun _ _ => rfl
    C_af := 1
    C_af_pos := zero_lt_one
    asymptotic_flatness_decay := by
      dsimp only
      rw [pullbackSym2_4_zero_id_minkowskiG4]
      intro x hx
      have hr_gt : 1 < ‖spatialProj4 x‖ := hx
      have hr_pos : 0 < ‖spatialProj4 x‖ := lt_trans zero_lt_one hr_gt
      refine ⟨?_, ?_, ?_⟩
      · intro μ ν
        change |minkowskiMat4 μ ν - minkowskiMat4 μ ν| ≤ 1 / ‖spatialProj4 x‖
        rw [sub_self, abs_zero]
        exact div_nonneg zero_le_one (le_of_lt hr_pos)
      · intro k μ ν
        change |pderiv4 k.succ (fun _ => minkowskiMat4 μ ν) x| ≤ 1 / ‖spatialProj4 x‖ ^ 2
        rw [pderiv4_const_zero, abs_zero]
        exact div_nonneg zero_le_one (pow_nonneg (le_of_lt hr_pos) 2)
      · intro j k μ ν
        have h1 : pderiv4 k.succ (fun _ : Vec4 => minkowskiMat4 μ ν) = fun _ => 0 := by
          funext z; exact pderiv4_const_zero k.succ _ z
        change |pderiv4 j.succ (pderiv4 k.succ (fun _ => minkowskiMat4 μ ν)) x| ≤
          1 / ‖spatialProj4 x‖ ^ 3
        rw [h1, pderiv4_const_zero, abs_zero]
        exact div_nonneg zero_le_one (pow_nonneg (le_of_lt hr_pos) 3)
    ϑ := minkowskiTheta4
    ϑ_smooth := minkowskiTheta4_smooth
    ϑ_stationary_rate := fun x _ => by
      rw [dirDeriv4_minkowskiTheta4]
      unfold stationaryVec4
      rw [basisVec4_apply]
      simp
    ϑ_timelike_gradient := minkowskiTheta4_timelike
    exterior_causal_diamonds_compact := minkowski_causalDiamond4_isCompact
    exterior_in_doc := fun R hR p _ => by
      have hRp1_pos : 0 < R + 1 := by linarith
      let e0 : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      let q_R : Vec3 := (R + 1) • e0
      have hq_norm : ‖q_R‖ = R + 1 := by
        have hsq : ‖q_R‖ ^ 2 = (R + 1) ^ 2 := by
          rw [vec3_norm_sq_eq_coords]
          have h0 : q_R 0 = R + 1 := by
            change (R + 1) * (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0 = R + 1
            simp
          have h1 : q_R 1 = 0 := by
            change (R + 1) * (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1 = 0
            simp
          have h2 : q_R 2 = 0 := by
            change (R + 1) * (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2 = 0
            simp
          rw [h0, h1, h2]
          ring
        have hsqrt := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg q_R), Real.sqrt_sq (le_of_lt hRp1_pos)] at hsqrt
      have hq_mem : q_R ∈ id '' exteriorBall3 R :=
        ⟨q_R, by change R < ‖q_R‖; linarith, rfl⟩
      let Δr : ℝ := ‖q_R - spatialProj4 p‖
      have hΔr_nn : 0 ≤ Δr := norm_nonneg _
      let Δt : ℝ := Δr + 1
      let a : Vec4 := spacetimePoint4 (p 0 - Δt) q_R
      let b : Vec4 := spacetimePoint4 (p 0 + Δt) q_R
      have ha_mem : a ∈ stationaryCylinder4 (id '' exteriorBall3 R) := by
        change spatialProj4 a ∈ id '' exteriorBall3 R
        rwa [spatialProj4_spacetimePoint4_eq]
      have hb_mem : b ∈ stationaryCylinder4 (id '' exteriorBall3 R) := by
        change spatialProj4 b ∈ id '' exteriorBall3 R
        rwa [spatialProj4_spacetimePoint4_eq]
      refine ⟨a, ha_mem, b, hb_mem, ?_, ?_⟩
      · refine causalIn4_minkowski_of_segment ?_ ?_
        · dsimp [a, Δt]
          rw [spacetimePoint4_zero_coord]
          linarith
        · rw [spatialProj4_sub_eq]
          dsimp [a, Δt, Δr]
          rw [spatialProj4_spacetimePoint4_eq, norm_sub_rev, spacetimePoint4_zero_coord]
          nlinarith
      · refine causalIn4_minkowski_of_segment ?_ ?_
        · dsimp [b, Δt]
          rw [spacetimePoint4_zero_coord]
          linarith
        · rw [spatialProj4_sub_eq]
          dsimp [b, Δt, Δr]
          rw [spatialProj4_spacetimePoint4_eq, spacetimePoint4_zero_coord]
          nlinarith
  }⟩

end TruthMines.Results.StationaryKillingPrehorizonExclusion
