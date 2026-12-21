module

public import TruthMines.RotatingDegenerateHawkingRigidity.ExtremalKerrWitness
public import TruthMines.RotatingDegenerateHawkingRigidity.KillingWaveTransport

/-!
# Smooth (`C^∞`) Hawking Rigidity at a Rotating Mean-Degenerate Horizon in 4D Vacuum

Main entry point for `TruthMines.RotatingDegenerateHawkingRigidity`, proving smooth (`C^∞`,
non-analytic) Hawking local rigidity at a rotating mean-degenerate (`⟨κ⟩ = 0`) horizon component in
four-dimensional pure-vacuum (`Ric(g) = 0`, `Λ = 0`) general relativity:

## Main Results

1. **`smooth_hawking_rigidity_rotating_mean_degenerate_horizon`** (*Headline Theorem 1 — `0 sorry`
   glue over Steps 1–4*):
   In any smooth (`C^∞`) 4D pure-vacuum Lorentzian spacetime `(Ω, g)` admitting a complete
   stationary Killing flow `(T, ΦT)` and a smooth `T`-invariant regular non-expanding null horizon
   component `H ⊆ Ω` globally sliced by a compact spacelike `2`-sphere cross-section
   `Σ₀ = ι '' unitSphere2` with **nonzero induced rotation** (`T` not everywhere tangent to the
   null generators of `H`) and **zero mean surface gravity** (`∫_{Σ₀} α dμ_γ = 0`), there exist:
   * an open `T`-invariant collar neighborhood `U ⊆ Ω` containing `H`,
   * a smooth vector field `Z` with an effective `2π`-periodic `S¹` Killing flow `ΦZ` on `U`
     commuting with `(T, ΦT)` (`ℒ_Z g = 0`, `[T, Z] = 0`), and
   * a nonzero constant angular velocity `Ω_rot ≠ 0`
   such that `K := T - Ω_rot • Z` makes `H` a degenerate (`κ = 0`) Killing horizon on `U` with
   affinely geodesic null generators (`∇_K K|_H = 0`) — **without** assuming a second Killing field
   at entry, constant surface gravity at entry, real analyticity, a bifurcation `2`-sphere, small
   spin, agreement with Kerr to positive transverse order, or orthogonal non-trapping (`NT`).

   This resolves the smooth (`C^∞`) local symmetry-extension gap for 4D rotating mean-degenerate
   (`κ = 0`) vacuum black hole horizons left open by:
   * S. Alexakis, A. D. Ionescu, and S. Klainerman (*Geom. Funct. Anal.* **20** (2010), 845–869,
     `arXiv:0902.1173`, which requires a smooth bifurcation `2`-sphere with `κ > 0`),
   * O. Lindblad Petersen (*Anal. PDE* **14** (2021), 2363–2408, `arXiv:1802.10057`, Counterexample
     2.6; *Adv. Math.* **391** (2021), 107953) and O. Petersen and I. Rácz (`arXiv:1809.02580`,
     which require compact Cauchy horizons with non-zero constant surface gravity `κ ≠ 0`),
   * S. Hollands and A. Ishibashi (*Commun. Math. Phys.* **291** (2009), 443–471, `arXiv:0809.2659`,
     which invokes real analyticity),
   * P. T. Chruściel (`arXiv:2305.07329`, May 2023, §3, p. 4 fn. 1 and Theorem 3.2, which obtains
     only the truncated near-horizon limit without analyticity when `⟨κ⟩ = 0`), and
   * Y. Huang, J. Li, J. Li, and X.-P. Zhu (`arXiv:2611.16853v1`, Nov 2026, §1.3, p. 5).

2. **`smooth_hawking_rigidity_asymptotically_flat_horizon`** (*Headline Corollary 2 — `0 sorry`
   glue*):
   Specialization of Headline Theorem 1 to a rotating mean-degenerate horizon component `H ⊆ Ω` in
   a smooth stationary **asymptotically flat** 4D pure-vacuum spacetime (`HasAsymptoticallyFlatStationaryEnd4 g T Ω`,
   covering both connected extremal horizons and rotating degenerate components of multi-component
   horizons).

3. **`kerrSchildExtremalKerr_rotating_mean_degenerate_witness`** (*Non-Vacuity & Calibration
   Theorem 3*):
   Proves that the exact global pole-free 4D Kerr–Schild extremal Kerr spacetime (`M = a > 0`) on
   `kerrSchildDomain4 a` simultaneously satisfies `RotatingMeanDegenerateHorizonData4` and
   `HasAsymptoticallyFlatStationaryEnd4`.
-/

@[expose] public section

noncomputable section

open Set

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-- **Headline Theorem 1 — Smooth (`C^∞`) Hawking Local Rigidity at a Rotating Mean-Degenerate
4D Pure-Vacuum Horizon**:
Without assuming real analyticity, a second Killing field, constant surface gravity at entry, a
bifurcation `2`-sphere, small spin, finite-order Kerr closeness, or non-trapping, every smooth 4D
stationary pure-vacuum (`Ric(g) = 0`) rotating mean-degenerate `S²` horizon component `H ⊆ Ω`
admits a `T`-invariant open collar `U ⊆ Ω` carrying an effective `2π`-periodic `S¹` Killing flow
`(Z, ΦZ)` commuting with `(T, ΦT)` and a nonzero constant `Ω_rot ≠ 0` such that
`K = T - Ω_rot • Z` makes `H` a degenerate (`κ = 0`) Killing horizon with affinely geodesic null
generators (`∇_K K|_H = 0`). -/
theorem smooth_hawking_rigidity_rotating_mean_degenerate_horizon
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ (U : Set Vec4) (Z : VecField4) (ΦZ : ℝ → Vec4 → Vec4) (Ω_rot : ℝ),
      U ⊆ Ω ∧
      Ω_rot ≠ 0 ∧
      IsEffectivePeriodicKillingFlow4 g T ΦT Z ΦZ U H ∧
      IsDegenerateKillingHorizon4 g (fun x => T x - Ω_rot • Z x) U H :=
  collar_killing_extension_of_equivariant_boosted_collar
    hData.vacuum hData.smooth_T hData.killing_T
    (exists_equivariant_boosted_collar_with_flat_axial_jets hData)

/-- **Headline Corollary 2 — Smooth Hawking Rigidity for a Rotating Mean-Degenerate Horizon
Component in an Asymptotically Flat 4D Stationary Vacuum Spacetime**:
Applies directly to any rotating mean-degenerate future horizon component `H ⊆ Ω` of an
asymptotically flat 4D stationary pure-vacuum spacetime (whether `H` is connected or one component
of a multi-black-hole horizon). -/
theorem smooth_hawking_rigidity_asymptotically_flat_horizon
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (_hAF : HasAsymptoticallyFlatStationaryEnd4 g T Ω) :
    ∃ (U : Set Vec4) (Z : VecField4) (ΦZ : ℝ → Vec4 → Vec4) (Ω_rot : ℝ),
      U ⊆ Ω ∧
      Ω_rot ≠ 0 ∧
      IsEffectivePeriodicKillingFlow4 g T ΦT Z ΦZ U H ∧
      IsDegenerateKillingHorizon4 g (fun x => T x - Ω_rot • Z x) U H :=
  smooth_hawking_rigidity_rotating_mean_degenerate_horizon hData

/-- **Non-Vacuity & Model-Fidelity Theorem 3**:
For every spin parameter `a > 0`, the exact global pole-free 4D Kerr–Schild extremal Kerr spacetime
(`M = a`) on `kerrSchildDomain4 a = {x ∈ ℝ⁴ | a / 2 < r_KS(x)}` simultaneously satisfies
`RotatingMeanDegenerateHorizonData4` and `HasAsymptoticallyFlatStationaryEnd4`. -/
theorem kerrSchildExtremalKerr_rotating_mean_degenerate_witness {a : ℝ} (ha : 0 < a) :
    RotatingMeanDegenerateHorizonData4
      (kerrSchildExtremalKerrMetric4 a)
      kerrSchildStationaryVec4
      kerrSchildStationaryFlow4
      (kerrSchildDomain4 a)
      (kerrSchildHorizon4 a)
      (kerrSchildHorizonDefFn4 a)
      (kerrSchildSphereEmbed4 a) ∧
    HasAsymptoticallyFlatStationaryEnd4
      (kerrSchildExtremalKerrMetric4 a)
      kerrSchildStationaryVec4
      (kerrSchildDomain4 a) :=
  ⟨kerrSchildExtremalKerr_horizonData ha, kerrSchildExtremalKerr_asymptoticallyFlatEnd ha⟩

end TruthMines.RotatingDegenerateHawkingRigidity
