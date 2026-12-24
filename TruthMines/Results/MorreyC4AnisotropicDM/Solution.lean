module

public import TruthMines.Results.MorreyC4AnisotropicDM.Statement

/-!
# Proofs of the Headline Claims for Right-`C₄`-Anisotropic Dacorogna–Marcellini Energies

Work in progress for early feedback: every claim is still `sorry`.

Planned proof (paper proof with exact computer-algebra certificates; see the early-review request):
* `RankOneConvex → Region`: left-rotation invariance reduces rank-one convexity to positivity of a
  `4 × 4` pencil `M(θ)`; `det M(θ)` is quadratic in `cos θ`.  `M(θ) + M(θ + π) = 2 M₀` forces
  `|γ| ≤ 2 / √3`, and the two regimes of `alphaPlus` come from the endpoint `cos θ = 1` and from
  the interior critical value of `cos θ`.
* `Region → Quasiconvex`: `c4DM` is affine in `α`, right rotation by `π / 4` maps `α` to `-α` and a
  right reflection maps `γ` to `-γ`, so it suffices to treat the two open boundary arcs; the merge
  point and the end `γ = 2 / √3` follow from closedness of quasiconvexity under locally uniform
  limits.  On each arc, heat-flow monotonicity holds because the dissipation density plus a
  null-Lagrangian correction is a sum of Hermitian squares, with multiplier and Gram blocks given
  exactly: over `ℚ(√3, √7)` as rational functions of the conic parameter on the conic arc, and
  over the function field of the genus-one arc on the other arc.
* `Quasiconvex → RankOneConvex`: `Quasiconvex.rankOneConvex` from
  `TruthMines.Results.MorreyAnisotropicDM.QCImpRC`.
* Non-polyconvexity for `γ > 1`: `c4DM γ α 1 = 4 - 4 γ < 0`, whereas a polyconvex positively
  `4`-homogeneous function is nonnegative.
-/

namespace TruthMines.Results.MorreyC4AnisotropicDM

public theorem rankOneConvex_c4DM_iff : Claim.rankOneConvex_c4DM_iff := by
  sorry

public theorem quasiconvex_c4DM_iff : Claim.quasiconvex_c4DM_iff := by
  sorry

public theorem quasiconvex_c4DM_iff_rankOneConvex : Claim.quasiconvex_c4DM_iff_rankOneConvex :=
  fun γ α => (quasiconvex_c4DM_iff γ α).trans (rankOneConvex_c4DM_iff γ α).symm

public theorem quasiconvex_not_polyconvex_on_genus_one_arc :
    Claim.quasiconvex_not_polyconvex_on_genus_one_arc := by
  sorry

end TruthMines.Results.MorreyC4AnisotropicDM
