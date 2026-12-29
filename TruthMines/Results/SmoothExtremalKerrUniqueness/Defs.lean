module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.Main

/-!
# Definitions for Smooth (`C^∞`, Non-Analytic) 4D Rotating Degenerate Vacuum Black Hole Uniqueness

Defines the hypothesis and conclusion structures for global smooth (`C^∞`, without real analyticity)
uniqueness of four-dimensional asymptotically flat stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`)
black hole exteriors with a single connected rotating degenerate (`κ = 0`) `S²` Killing horizon
collar (`Q = Ψ₃(exteriorBall3 1)`), global regularity (`temporal_function`), and orthogonal
nontrapping (`NT`):

1. **`AsymptoticallyFlatRotatingDegenerateVacuumExterior4`**:
   Extends `RotatingDegenerateVacuumExterior4` (which carries a single `S²` horizon boundary, a
   two-sided smooth vacuum collar with an effective `2π`-periodic rotational Killing field
   `(Z_col, Φ_col, Ω_rot ≠ 0)`, `temporal_function` with `T(ϑ) = 1` and timelike gradient, and
   orthogonal nontrapping `NT`) solely with a single stationary asymptotically flat outer end chart
   `(R_end, Q_end, Φ_end, Φ_end_inv, τ_end, C_af)` imposing `O₂(r⁻¹)` metric decay and
   `g_{0i} = O₂(r⁻²)` ADM rest-frame / zero-NUT-charge decay (**weaker than** the 6-derivative
   `O₆` + explicit `2 M / r` asymptotic hypothesis of Huang–Li–Li–Zhu `arXiv:2611.16853v1`,
   Definition 1.1(1), eq. `(1.1)`, and comparable to Alexakis `arXiv:2612.32747v1`, Definition 1.2).
   No global axisymmetry, real analyticity, non-vanishing Weyl-gradient (`dρ ≠ 0`), spacelike
   ergosurface-gradient (`(E)`, `g⁻¹(dX, dX) ≠ 0` for `X = g(T, T)`), absence of ergoregion
   islands, or collar Mars–Simon hypothesis is assumed.
2. **`GlobalSmoothExteriorAxisymmetry4`**:
   Global smooth (`C^∞`) extension of `S.toExterior.Z_col` across the entire exterior spacetime
   `E = ℝ × S.toExterior.Q` as a complete effective `2π`-periodic Killing flow `(Z, Φ)` commuting
   with `T = stationaryVec4`, satisfying global Papapetrou–Carter circularity on `E` and exact
   spacelike-orbit / orbit-area positivity (`g(Z, Z) > 0` and `W[T, Z] > 0`) everywhere off the
   symmetry axis `{x ∈ E | Z(x) = 0}`.
3. **`GlobalExtremalKerrIsometry4`**:
   Global smooth (`C^∞`) time- and rotation-equivariant Lorentzian isometry
   `Υ : (E, S.toExterior.g) ≃ (ℝ × extremalKerrExterior3 M, kerrSchildKerrMetric4 M a)` onto the
   4D extremal Kerr exterior with uniquely determined parameters `M > 0`, `|a| = M`, and
   `S.toExterior.Ω_rot = a / (2 M²)`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-- Lifted 4D stationary asymptotically flat end embedding
`Φ̂_end(t, y) = (t + τ_end(y), Φ_end(y))`, mapping `∂_0 = stationaryVec4` identically to
`stationaryVec4`. -/
def stationaryEndMap4 (τ_end : Vec3 → ℝ) (Φ_end : Vec3 → Vec3) (x : Vec4) : Vec4 :=
  spacetimePoint4 (x 0 + τ_end (spatialProj4 x)) (Φ_end (spatialProj4 x))

/-- Smooth (`C^∞`, non-analytic) 4D asymptotically flat stationary pure-vacuum exterior spacetime
with a connected rotating degenerate (`κ = 0`) `S²` Killing horizon collar satisfying global
regularity (`temporal_function`) and orthogonal nontrapping (`NT`).

Adds to `RotatingDegenerateVacuumExterior4` only a standard stationary asymptotically flat end
chart `Φ̂_end(t, y) = (t + τ_end(y), Φ_end(y))` on `ℝ × {y ∈ ℝ³ | ‖y‖ > R_end}` covering the outer
region of `Q` and satisfying `g_{μν} = η_{μν} + O₂(‖y‖⁻¹)` together with the zero-NUT-charge /
ADM rest-frame mixed decay `g_{0i} = O₂(‖y‖⁻²)` (cf. Huang–Li–Li–Zhu `arXiv:2611.16853v1`,
Definition 1.1(1), eq. `(1.1)`). -/
structure AsymptoticallyFlatRotatingDegenerateVacuumExterior4 where
  toExterior : RotatingDegenerateVacuumExterior4
  R_end : ℝ
  R_end_pos : 0 < R_end
  Q_end : Set Vec3
  Q_end_open : IsOpen Q_end
  Q_end_sub_Q : Q_end ⊆ toExterior.Q
  Φ_end : Vec3 → Vec3
  Φ_end_inv : Vec3 → Vec3
  τ_end : Vec3 → ℝ
  Φ_end_smooth :
    ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Φ_end y i) (exteriorBall3 R_end)
  Φ_end_inv_smooth :
    ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Φ_end_inv q i) Q_end
  τ_end_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) τ_end (exteriorBall3 R_end)
  Φ_end_maps : MapsTo Φ_end (exteriorBall3 R_end) Q_end
  Φ_end_inv_maps : MapsTo Φ_end_inv Q_end (exteriorBall3 R_end)
  Φ_end_left_inv : ∀ y ∈ exteriorBall3 R_end, Φ_end_inv (Φ_end y) = y
  Φ_end_right_inv : ∀ q ∈ Q_end, Φ_end (Φ_end_inv q) = q
  /-- The asymptotic end chart covers the entire outer region of `toExterior.Q`. -/
  end_covers_outer :
    ∃ R_cov > (1 : ℝ),
      ∀ q ∈ toExterior.Q, R_cov < euclidNorm3 (toExterior.Ψ₃_inv q) → q ∈ Q_end
  /-- Bounded balls in the asymptotic end chart remain bounded in `Ψ₃_inv` (single outer end). -/
  end_proper_at_infinity :
    ∀ B > R_end, ∃ R_B > (1 : ℝ),
      ∀ q ∈ Q_end, euclidNorm3 (Φ_end_inv q) ≤ B →
        euclidNorm3 (toExterior.Ψ₃_inv q) ≤ R_B
  C_af : ℝ
  C_af_pos : 0 < C_af
  /-- Standard `O₂(‖y‖⁻¹)` asymptotic flatness with `O₂(‖y‖⁻²)` mixed `0i` components in the
  stationary end chart `stationaryEndMap4 τ_end Φ_end`. -/
  asymptotic_flatness_decay :
    let g_end : Sym2Field4 := pullbackSym2_4 (stationaryEndMap4 τ_end Φ_end) toExterior.g
    ∀ x ∈ stationaryCylinder4 (exteriorBall3 R_end),
      let r : ℝ := euclidNorm3 (spatialProj4 x)
      (∀ μ ν : Fin 4,
        |g_end x μ ν - minkowskiMat4 μ ν| ≤ C_af / r) ∧
      (∀ i : Fin 3,
        |g_end x 0 i.succ| ≤ C_af / r ^ 2) ∧
      (∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ C_af / r ^ 2) ∧
      (∀ (k i : Fin 3),
        |pderiv4 k.succ (fun z => g_end z 0 i.succ) x| ≤ C_af / r ^ 3) ∧
      (∀ (j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ C_af / r ^ 3) ∧
      (∀ (j k i : Fin 3),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z 0 i.succ)) x| ≤ C_af / r ^ 4)

/-- Global smooth (`C^∞`) `ℝ × U(1)` exterior rotational symmetry, global Papapetrou–Carter
circularity, and off-axis spacelike orbit-area positivity on all of `E = ℝ × S.toExterior.Q`
(degenerate `κ = 0` counterpart of Radu `arXiv:2609.23872v3`, Proposition 5.2, established without
real analyticity). -/
structure GlobalSmoothExteriorAxisymmetry4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) where
  W_col' : Set Vec3
  Z : VecField4
  Φ : ℝ → Vec4 → Vec4
  W_col'_open : IsOpen W_col'
  W_col'_sub : W_col' ⊆ S.toExterior.W_col
  horizon_sub_W_col' : S.toExterior.horizonSection3 ⊆ W_col'
  periodic_flow :
    IsEffectivePeriodicKillingFlow4 Z Φ S.toExterior.g S.toExterior.exteriorDomain
  agrees_on_collar :
    ∀ x ∈ stationaryCylinder4 (W_col' ∩ S.toExterior.Q), Z x = S.toExterior.Z_col x
  circularity :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.toExterior.g S.toExterior.exteriorDomain
  axis_nonempty :
    ∃ x ∈ S.toExterior.exteriorDomain, Z x = 0
  spacelike_and_orbit_area_pos_off_axis :
    ∀ x ∈ S.toExterior.exteriorDomain,
      (Z x = 0 ↔ killingNorm4 Z S.toExterior.g x = 0) ∧
      (Z x = 0 ↔ orbitAreaInvariant4 stationaryVec4 Z S.toExterior.g x = 0) ∧
      (Z x ≠ 0 →
        0 < killingNorm4 Z S.toExterior.g x ∧
        0 < orbitAreaInvariant4 stationaryVec4 Z S.toExterior.g x)

/-- Global smooth (`C^∞`) time- and rotation-equivariant Lorentzian isometry identifying
`(S.toExterior.exteriorDomain, S.toExterior.g)` with the 4D extremal Kerr exterior
`(stationaryCylinder4 (extremalKerrExterior3 M), kerrSchildKerrMetric4 M a)` at uniquely
determined extremal parameters `M > 0`, `|a| = M`, `S.toExterior.Ω_rot = a / (2 M²)`. -/
structure GlobalExtremalKerrIsometry4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) extends
    GlobalSmoothExteriorAxisymmetry4 S where
  M : ℝ
  a : ℝ
  M_pos : 0 < M
  extremal_spin : |a| = M
  horizon_angular_velocity_eq : S.toExterior.Ω_rot = a / (2 * M ^ 2)
  Υ : Vec4 → Vec4
  Υ_inv : Vec4 → Vec4
  Υ_smooth :
    ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Υ x μ) S.toExterior.exteriorDomain
  Υ_inv_smooth :
    ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Υ_inv y μ)
      (stationaryCylinder4 (extremalKerrExterior3 M))
  Υ_maps :
    MapsTo Υ S.toExterior.exteriorDomain (stationaryCylinder4 (extremalKerrExterior3 M))
  Υ_inv_maps :
    MapsTo Υ_inv (stationaryCylinder4 (extremalKerrExterior3 M)) S.toExterior.exteriorDomain
  Υ_left_inv :
    ∀ x ∈ S.toExterior.exteriorDomain, Υ_inv (Υ x) = x
  Υ_right_inv :
    ∀ y ∈ stationaryCylinder4 (extremalKerrExterior3 M), Υ (Υ_inv y) = y
  metric_pullback_eq :
    ∀ x ∈ S.toExterior.exteriorDomain,
      pullbackSym2_4 Υ (kerrSchildKerrMetric4 M a) x = S.toExterior.g x
  stationary_equivariant :
    ∀ (s : ℝ), ∀ x ∈ S.toExterior.exteriorDomain,
      Υ (stationaryFlow4 s x) = stationaryFlow4 s (Υ x)
  axial_equivariant :
    ∀ (θ : ℝ), ∀ x ∈ S.toExterior.exteriorDomain,
      Υ (Φ θ x) = axialFlow4 θ (Υ x)

/-- The extremal Kerr parameters `(M, a)` (`M > 0`, `|a| = M`) are uniquely determined by the
nonzero horizon angular velocity `Ω_rot = a / (2 M²)`: specifically `M = 1 / (2 |Ω_rot|)` and
`a = 1 / (2 Ω_rot)`. -/
lemma extremal_parameters_eq_of_angular_velocity4
    {M a Ω_rot : ℝ} (hM : 0 < M) (ha : |a| = M) (hΩ_eq : Ω_rot = a / (2 * M ^ 2)) :
    Ω_rot ≠ 0 ∧ M = 1 / (2 * |Ω_rot|) ∧ a = 1 / (2 * Ω_rot) := by
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at ha
    linarith
  have h2M2_pos : 0 < 2 * M ^ 2 := by positivity
  have hΩ_ne : Ω_rot ≠ 0 := by
    rw [hΩ_eq]
    exact div_ne_zero ha_ne (ne_of_gt h2M2_pos)
  have habs_Ω : |Ω_rot| = 1 / (2 * M) := by
    rw [hΩ_eq, abs_div, ha, abs_of_pos h2M2_pos]
    field_simp [ne_of_gt hM]
  have habs_pos : 0 < |Ω_rot| := abs_pos.mpr hΩ_ne
  have hM_val : M = 1 / (2 * |Ω_rot|) := by
    rw [habs_Ω]
    field_simp [ne_of_gt hM]
  have ha_sq : a ^ 2 = M ^ 2 := by
    rw [← sq_abs a, ha]
  have ha_val : a = 1 / (2 * Ω_rot) := by
    rw [hΩ_eq]
    field_simp [ha_ne, ne_of_gt hM]
    linarith [ha_sq]
  exact ⟨hΩ_ne, hM_val, ha_val⟩

/-- Uniqueness of extremal Kerr parameters `(M, a)` matching a given horizon angular velocity
`Ω_rot`. -/
lemma extremal_parameters_unique_of_angular_velocity4
    {M₁ a₁ M₂ a₂ Ω_rot : ℝ}
    (hM₁ : 0 < M₁) (ha₁ : |a₁| = M₁) (hΩ₁ : Ω_rot = a₁ / (2 * M₁ ^ 2))
    (hM₂ : 0 < M₂) (ha₂ : |a₂| = M₂) (hΩ₂ : Ω_rot = a₂ / (2 * M₂ ^ 2)) :
    M₁ = M₂ ∧ a₁ = a₂ := by
  obtain ⟨_, hM₁_eq, ha₁_eq⟩ := extremal_parameters_eq_of_angular_velocity4 hM₁ ha₁ hΩ₁
  obtain ⟨_, hM₂_eq, ha₂_eq⟩ := extremal_parameters_eq_of_angular_velocity4 hM₂ ha₂ hΩ₂
  exact ⟨hM₁_eq.trans hM₂_eq.symm, ha₁_eq.trans ha₂_eq.symm⟩

lemma stationaryCylinder4_mono {A B : Set Vec3} (h : A ⊆ B) :
    stationaryCylinder4 A ⊆ stationaryCylinder4 B :=
  fun _ hx => h hx

lemma contDiff_spacetimePoint4_zero :
    ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) := by
  rw [contDiff_pi]
  intro μ
  refine Fin.cases ?_ ?_ μ
  · exact contDiff_const
  · intro i
    exact (coordCLM3 i).contDiff

lemma contDiffOn_matrix_inv_entry4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ μ ν) Ω := by
  intro x hx
  exact (contDiffAt_matrix_inv_entry4
    (fun a b => (hg a b).contDiffAt (hΩ.mem_nhds hx))
    (hdet x hx) μ ν).contDiffWithinAt

lemma contDiffOn_inv_metric_entry4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ μ ν) U := by
  intro x hx
  exact (contDiffAt_matrix_inv_entry4
    (fun a b => (hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx))
    (ne_of_lt (hg.lorentzian x hx).det_neg) μ ν).contDiffWithinAt

lemma contDiffOn_sqrt_neg_det4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Real.sqrt (-(g x).det)) U := by
  intro x hx
  have hdet : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (g z).det) x :=
    contDiffAt_matrix_det4 fun a b => (hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx)
  have hpos : 0 < -(g x).det := neg_pos.mpr (hg.lorentzian x hx).det_neg
  exact (hdet.neg.sqrt (ne_of_gt hpos)).contDiffWithinAt

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
