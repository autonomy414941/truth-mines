module

public import TruthMines.VacuumTrappedSurfaces.VacuumSeed

/-!
# Trapped 2-spheres in smooth 3D Einstein vacuum initial data arbitrarily close to Minkowski in `H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))`

Main entry point for `TruthMines.VacuumTrappedSurfaces`, establishing an unconditional negative
answer to the open question of Jonathan Luk and Georgios Moschidis (*On the non-existence of
trapped surfaces under low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024), no. 4,
1463–1504, `arXiv:2204.09855v3`, Section 1, p. 2, immediately after Propositions 1.3–1.4):

> "In view of Propositions 1.3 and 1.4, it is perhaps of interest to understand whether the
> constraint equations in vacuum together with a smallness assumption of `(g, k) ∈ H^{3/2} × H^{1/2}`
> would be sufficient to rule out trapped surfaces in the absence of symmetry."

## Main Result

* **`exists_smooth_vacuum_trapped_surface_small_H32_H12`**: For every `ε > 0`, there exist
  globally `C^∞` smooth symmetric covariant `(0, 2)` tensor fields `(g, k)` on `ℝ³` and a radius
  `0 < r < 1` such that:
  1. `(g, k)` is a globally defined Riemannian metric and second fundamental form satisfying the
     exact nonlinear 3D Einstein vacuum constraint equations on all of `ℝ³`
     (`SatisfiesVacuumConstraints3 g k Set.univ`):
     `R(g) + (tr_g k)² - |k|_g² = 0` and `(div_g k)_i - ∂_i (tr_g k) = 0`.
  2. The explicit `C^∞` smooth, connected, compact embedded round Euclidean `2`-sphere
     `roundSphere3 r hr` (`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`, defined by `‖x‖² - r² = 0`) is a
     trapped surface in `(B(0, 1), g, k)` (`IsTrappedSurface3 g k (roundSphere3 r hr)
     (Metric.ball 0 1)`, matching Definition 3.3, Section 3.3, p. 5 of `arXiv:2204.09855v3`):
     both outgoing and ingoing null mean curvatures `tr_{S,g} k ± H_g` are strictly negative
     everywhere on `{‖x‖ = r}` (concretely at radius `r = (41 / 20) / 2^{5n + 2^n}`).
  3. Under the open-domain restriction norms `‖·‖_{H^s(Ω)} = inf { ‖ũ‖_{H^s(ℝ³)} : ũ|_Ω = · }`
     summed over Cartesian components (`sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`, matching
     Section 3.5, Definitions 3.8–3.9, p. 7 and the inhomogeneous Bessel-potential Fourier norm
     `(∫ (1 + ‖ξ‖²)^s |𝓕 u(ξ)|² dξ)^{1/2}` under Mathlib's `e^{-2πi ⟨x, ξ⟩}` Fourier convention,
     cf. Section 5, Lemmas 5.3–5.4, p. 17 of `arXiv:2204.09855v3`, equivalent up to fixed
     `s`-dependent constants including `2π` factors to the Littlewood–Paley `B^s_{2,2}(ℝ³)` norm of
     Definition 3.8),
     `(g - e)|_{B(0, 1)} ∈ H^{3/2}(B(0, 1))`, `k|_{B(0, 1)} ∈ H^{1/2}(B(0, 1))`, and
     `‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`.

## Scope Note

In Theorem 1.1 and Propositions 1.3–1.4 of `arXiv:2204.09855v3`, initial data norms are measured on
an open domain `Ω ⊆ ℝ³` (specifically `Ω = B(0, 1)` in Proposition 1.3 and `Ω = B(0, R)` in
Proposition 1.4) via the restriction norm of Definition 3.9. Our initial data sets `(g, k)` are
globally `C^∞` solutions of the 3D Einstein vacuum constraint equations on all of `ℝ³` with proved
exterior upper bounds `∂^m (g - I₃)(x) = O(‖x‖^{-1/2 - m})` (`m ≤ 2`) and
`∂^m k(x) = O(‖x‖^{-5/4 - m})` (`m ≤ 1`) as `‖x‖ → ∞`, achieving arbitrarily small
`H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` restriction norm on `B(0, 1)`. This resolves the local
open-domain restriction formulation on `B(0, 1)` (confirming sharpness of the Besov space
`B^{3/2}_{2,1}(Ω) × B^{1/2}_{2,1}(Ω)` in Luk–Moschidis Theorem 1.1 even for smooth 3D Einstein
vacuum data); it does not bound the global norm `‖g - e‖_{H^{3/2}(ℝ³)} + ‖k‖_{H^{1/2}(ℝ³)}` on all
of `ℝ³` (cf. Proposition 1.2 and Problems 2.1–2.2 of `arXiv:2204.09855v3`).
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace TruthMines.VacuumTrappedSurfaces

/-- **Unconditional negative resolution of the Luk–Moschidis 3D Einstein vacuum
`H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` trapped-surface question** (`arXiv:2204.09855v3`, Section 1,
p. 2): for every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data
`(g, k)` satisfying the exact vacuum constraint equations on all of `ℝ³` and a radius `0 < r < 1`
such that the explicit `C^∞` smooth connected round `2`-sphere `roundSphere3 r hr`
(`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`) is trapped in `(B(0, 1), g, k)` while
`‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`. -/
theorem exists_smooth_vacuum_trapped_surface_small_H32_H12 {ε : ℝ} (hε : 0 < ε) :
    ∃ (g k : Sym2Field3) (r : ℝ) (hr : 0 < r),
      r < 1 ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball (0 : Vec3) 1) ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε :=
  exists_compressed_vacuum_trapped_surface lukMoschidisVacuumSeed hε

end TruthMines.VacuumTrappedSurfaces
