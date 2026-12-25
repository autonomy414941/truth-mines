module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.Statement
import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarWaveClosure
import TruthMines.Results.RotatingDegenerateHawkingRigidity.ExtremalKerrWitness
import TruthMines.Results.RotatingDegenerateHawkingRigidity.HorizonCollarConstruction

/-!
# Smooth (`C^∞`) Hawking Rigidity at a Rotating Mean-Degenerate Horizon in 4D Vacuum

Main entry point for `TruthMines.Results.RotatingDegenerateHawkingRigidity`, proving smooth (`C^∞`,
non-analytic) Hawking local rigidity at a rotating mean-degenerate (`⟨κ⟩ = 0`) horizon component in
four-dimensional pure-vacuum (`Ric(g) = 0`, `Λ = 0`) general relativity:

## Main Results

1. **`smooth_hawking_rigidity_rotating_mean_degenerate_horizon`** (*Headline Theorem*):
   In any smooth (`C^∞`) 4D pure-vacuum Lorentzian spacetime `(Ω, g)` admitting a complete
   stationary Killing flow `(T, ΦT)` and a smooth embedded regular non-expanding null horizon
   component `H = {x ∈ Ω | f_H x = 0}` cut out by a smooth `ΦT`-invariant defining function `f_H`
   on `Ω` (`f_H ∘ ΦT_s = f_H` throughout `Ω`) and globally sliced by a compact spacelike
   `2`-sphere cross-section `Σ₀ = ι '' unitSphere2 ⊆ H` with **nonzero induced rotation** (`T` not
   everywhere tangent to the null generators of `H`) and **zero mean surface gravity**
   (`∫_{Σ₀} α dμ_γ = 0`), there exist:
   * an open `T`-invariant collar neighborhood `U ⊆ Ω` containing `H`,
   * a smooth vector field `Z` with an effective `2π`-periodic `S¹` Killing flow `ΦZ` on `U`
     commuting with `(T, ΦT)` (`ℒ_Z g = 0`, `[T, Z] = 0`), and
   * a nonzero constant angular velocity `Ω_rot ≠ 0`
   such that `K := T - Ω_rot • Z` makes `H` a degenerate (`κ = 0`) Killing horizon on `U` with
   affinely geodesic null generators (`∇_K K|_H = 0`) — **without** assuming a second Killing field
   at entry, constant surface gravity at entry, real analyticity, a bifurcation `2`-sphere, a
   spacelike-graph condition (`Λ > 0`), small spin, agreement with Kerr to positive transverse
   order, or orthogonal non-trapping (`NT`).

   **Scope of the `ΦT`-invariant defining function hypothesis (`fH_stationary`) and local
   `4`-manifold embedding**:
   Zero-set invariance `ΦT_s(H) = H` and transversality of `T` to a spatial shell `S ≅ S² × (-ε, ε)`
   alone give local flow coordinates near `S`, whereas global `ΦT`-invariance `f_H ∘ ΦT_s = f_H`
   throughout a two-sided open neighborhood `Ω` of `H` is an additional global collar assumption
   (by contrast, Chruściel–Costa *Astérisque* **321** (2008), Theorem 4.5, establishes a global
   stationary product only on the one-sided exterior domain of outer communications and its future
   horizon boundary). A global two-sided stationary product decomposition `Ω ≅ ℝ × S² × (-ε, ε)` is
   a **sufficient** condition for `fH_stationary` on `Ω` (as in two-sided stationary Gaussian null
   or Kerr–Schild horizon collars; cf. Hollands–Ishibashi `arXiv:0809.2659`, §2, and our global
   Kerr–Schild witness `kerrSchildHorizonDefFn4`, with `ℝ × S² × (-ε, ε)` embedding smoothly as an
   open subset `Ω ⊆ ℝ × (ℝ³ \ {0}) ⊂ ℝ⁴`). Conversely, `fH_stationary` on `Ω` does not require the
   unshrunk domain `Ω` itself to be globally `ℝ × S² × (-ε, ε)` (`RotatingMeanDegenerateHorizonData4`
   imposes stationary-slicing injectivity only on `H`), and `exists_stationary_gnc_collar` in
   `HorizonCollarConstruction.lean` establishes a smooth injective stationary product decomposition
   after shrinking `Ω` to a smaller `ΦT`-invariant open neighborhood of `H`.

   This resolves the smooth (`C^∞`) local symmetry-extension gap for such 4D rotating
   mean-degenerate (`κ = 0`) pure-vacuum black hole horizons left open by:
   * S. Alexakis, A. D. Ionescu, and S. Klainerman (*Geom. Funct. Anal.* **20** (2010), 845–869,
     `arXiv:0902.1173`, which requires a smooth bifurcation `2`-sphere with `κ > 0`),
   * O. Lindblad Petersen (*Anal. PDE* **14** (2021), 2363–2408, `arXiv:1802.10057`, Counterexample
     2.6; *Adv. Math.* **391** (2021), 107953) and O. Petersen and I. Rácz (`arXiv:1809.02580`,
     which require compact Cauchy horizons with non-zero constant surface gravity `κ ≠ 0`),
   * S. Hollands and A. Ishibashi (*Commun. Math. Phys.* **291** (2009), 443–471, `arXiv:0809.2659`,
     which invokes real analyticity),
   * P. T. Chruściel (`arXiv:2305.07329`, May 2023, §3, p. 4 fn. 1 and Theorem 3.2, which obtains
     only the truncated near-horizon limit without analyticity when `⟨κ⟩ = 0`),
   * Y. Zhou (`arXiv:2611.11495v2`, Dec 2026, §1–2, pp. 2 and 5, Theorems 1.1–1.2, which assumes at
     entry that `K` already generates a degenerate Killing horizon off `H` and imposes the
     spacelike-graph condition `F - |h + dψ|²_γ > 0`, strictly forcing `Λ > 0` and selecting the
     cosmological branch of extremal Kerr–de Sitter where `t = -log|r| + ψ` is timelike; in pure
     vacuum `Λ = 0`, `Γ_DL |∇r|_g² = +r² + O(|r|³) > 0` is spacelike, so hyperbolic backward energy
     estimates in `-log|r|` do not apply), and
   * Y. Huang, J. Li, J. Li, and X.-P. Zhu (`arXiv:2611.16853v1`, Nov 2026, §1.3, p. 5).

2. **`kerrSchildExtremalKerr_rotating_mean_degenerate_witness`** and
   **`kerrSchildExtremalKerr_hawking_rigidity_conclusion_witness`** (*Complete Entry & Explicit Exit
   Non-Vacuity and Model-Fidelity Theorems*):
   Proves that the exact global pole-free 4D Kerr–Schild extremal Kerr spacetime (`M = a > 0`) on
   `kerrSchildDomain4 a` simultaneously satisfies all entry hypotheses
   (`RotatingMeanDegenerateHorizonData4`, including `Ric(g_KS) = 0`, `f_H ∘ ΦT_s = f_H`, `θ = 0`,
   nonzero rotation, and `⟨κ⟩ = 0`) **and**, with the explicit collar `U = kerrSchildDomain4 a`,
   axial Killing flow `(Z, ΦZ) = (kerrSchildAxialVec4, kerrSchildAxialFlow4)`, and angular velocity
   `Ω_rot = -1 / (2 * a) ≠ 0`, satisfies the exact exit predicates
   `IsEffectivePeriodicKillingFlow4` and `IsDegenerateKillingHorizon4`.
-/

noncomputable section

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-- **Headline Theorem — Smooth (`C^∞`) Hawking Local Rigidity at a Rotating Mean-Degenerate
4D Pure-Vacuum Horizon**: proves `Claim.smooth_hawking_rigidity_rotating_mean_degenerate_horizon`. -/
public theorem smooth_hawking_rigidity_rotating_mean_degenerate_horizon :
    Claim.smooth_hawking_rigidity_rotating_mean_degenerate_horizon := by
  intro g T ΦT Ω H f_H ι hData
  exact collar_killing_extension_of_stationary_gnc_collar
    hData (exists_stationary_gnc_collar hData)

private theorem kerrSchildExtremalKerr_nonvacuity_and_exit_calibration :
    ∀ {a : ℝ}, 0 < a →
      RotatingMeanDegenerateHorizonData4
        (kerrSchildExtremalKerrMetric4 a)
        kerrSchildStationaryVec4
        kerrSchildStationaryFlow4
        (kerrSchildDomain4 a)
        (kerrSchildHorizon4 a)
        (kerrSchildHorizonDefFn4 a)
        (kerrSchildSphereEmbed4 a) ∧
      ((-1 / (2 * a) : ℝ) ≠ 0 ∧
        IsEffectivePeriodicKillingFlow4
          (kerrSchildExtremalKerrMetric4 a)
          kerrSchildStationaryVec4
          kerrSchildStationaryFlow4
          kerrSchildAxialVec4
          kerrSchildAxialFlow4
          (kerrSchildDomain4 a)
          (kerrSchildHorizon4 a) ∧
        IsDegenerateKillingHorizon4
          (kerrSchildExtremalKerrMetric4 a)
          (fun x => kerrSchildStationaryVec4 x - (-1 / (2 * a) : ℝ) • kerrSchildAxialVec4 x)
          (kerrSchildDomain4 a)
          (kerrSchildHorizon4 a)) :=
  fun ha =>
    ⟨kerrSchildExtremalKerr_rotating_mean_degenerate_witness ha,
     kerrSchildExtremalKerr_hawking_rigidity_conclusion_witness ha⟩

end TruthMines.Results.RotatingDegenerateHawkingRigidity
