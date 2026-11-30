import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TruthMines.Frontier
import TruthMines.SphericalSoftPacking.Defs
import TruthMines.SphericalSoftPacking.GramEnergy
import TruthMines.SphericalSoftPacking.UpperBound
import TruthMines.SphericalSoftPacking.LowerBound
import TruthMines.SphericalSoftPacking.SubspaceCrossCut

/-!
# Named Questions and Frontier for Spherical Soft-Packing Energy

This module proves the full orthoplex-bound asymptotic limit
```
  lim_{t → +∞} minSoftPackingEnergy (n + k) n t = 4 * k * (k - 1)   (2 ≤ k ≤ n),
```
resolving Conjecture 1 (Eq. 92) of Nikola Zlatanov (`arXiv:2608.25805v1`, Aug 2026) in full
generality (`n ≥ 4`, `3 ≤ k ≤ n - 1`) and uniformly recovering both endpoints (`k = 2` and `k = n`).

It also registers the settled theorems and the next open mathematical questions in this vein for
`#frontier` and `#frontier_json`.
-/

set_option autoImplicit false

namespace TruthMines.SphericalSoftPacking

open Filter Finset

/-- **Unified Orthoplex-Bound Limit Theorem**: For every `n ≥ 2` and `2 ≤ k ≤ n`,
the minimum Gaussian soft-packing energy of `n + k` unit vectors in `ℝ^n` converges to
`4 * k * (k - 1)` as `t → +∞`. -/
theorem tendsto_minSoftPackingEnergy_orthoplex {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    Tendsto (fun t => minSoftPackingEnergy (n + k) n t) atTop
      (nhds (4 * (k : ℝ) * ((k : ℝ) - 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := eventually_minSoftPackingEnergy_le hk2 hkn (ε / 2) (half_pos hε)
  have hlo := eventually_le_minSoftPackingEnergy hk2 hkn (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hup.and hlo)
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hT t ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Settled questions -/

/-- **Zlatanov's Conjecture 1 (`arXiv:2608.25805v1`, Conjecture 1 / Eq. 92)**:
For every fixed `n ≥ 4` and `3 ≤ k ≤ n - 1`, the optimal high-SNR leading coefficient in the
intermediate orthoplex-bound range satisfies `K^*_{n+k, n} = 4 * k * (k - 1)`. -/
@[open_question, search_keys "2608.25805" "Zlatanov" "4k(k-1)"]
def ZlatanovConjecture1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → k ≤ n - 1 →
    Tendsto (fun t => minSoftPackingEnergy (n + k) n t) atTop
      (nhds (4 * (k : ℝ) * ((k : ℝ) - 1)))

theorem zlatanovConjecture1_proved : ZlatanovConjecture1 :=
  fun _ _ _ hk3 hkn1 => tendsto_minSoftPackingEnergy_orthoplex (by omega) (by omega)

/-- **Full Orthoplex-Bound Limit (`2 ≤ k ≤ n`)**:
Asymptotic evaluation `lim_{t → +∞} V_t(n + k, n) = 4 * k * (k - 1)` for every fixed `n, k` in
the orthoplex-bound range, covering both endpoints `k = 2` and `k = n` as well as the intermediate
range `3 ≤ k ≤ n - 1`. -/
@[open_question, search_keys "2608.25805" "Zlatanov" "orthoplex"]
def OrthoplexSoftPackingLimit : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n →
    Tendsto (fun t => minSoftPackingEnergy (n + k) n t) atTop
      (nhds (4 * (k : ℝ) * ((k : ℝ) - 1)))

theorem orthoplexSoftPackingLimit_proved : OrthoplexSoftPackingLimit :=
  fun _ _ hk2 hkn => tendsto_minSoftPackingEnergy_orthoplex hk2 hkn

/-- **Convex-Kernel Gram Energy Lower Bound**:
Standalone discrete-geometry inequality: for any `r + 1 ≤ s`, any points `x : Fin s → Fin r → ℝ`,
and any convex, monotone, nonnegative kernel `f : ℝ → ℝ`,
`∑_{a ≠ b} f (⟨x a, x b⟩) ≥ f 0 * (s - r) * (s - r - 1)`. -/
@[open_question, search_keys "convex kernel Gram energy" "orthoplex"]
def ConvexKernelGramEnergyLowerBound : Prop :=
  ∀ (r s : ℕ), r + 1 ≤ s →
    ∀ (x : Fin s → (Fin r → ℝ)) (f : ℝ → ℝ),
      ConvexOn ℝ Set.univ f → Monotone f → (∀ u, 0 ≤ f u) →
        f 0 * ((s : ℝ) - (r : ℝ)) * ((s : ℝ) - (r : ℝ) - 1) ≤
          ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b))

theorem convexKernelGramEnergyLowerBound_proved : ConvexKernelGramEnergyLowerBound :=
  fun _ _ hs x _ hf_conv hf_mono hf_nn =>
    convex_kernel_gram_energy_lower_bound hs x hf_conv hf_mono hf_nn

/-- **Pure Subspace Cross-Cut Log-Energy Lower Bound (without spherical geometry)**:
For every subspace `U ≤ (Fin s → ℝ)` of dimension `d ≥ 2` and every symmetric real `s × s` matrix
`H` such that every sign-changing vector `α ∈ U` satisfies
`0 ≤ ∑ a, ∑ b, max 0 (α a) * max 0 (-α b) * H a b`, the unconditional bound
`d * (d - 1) ≤ ∑_{a ≠ b} exp (H a b)` holds without spherical-code dimension boosting. -/
@[open_question, search_keys "subspace cross-cut" "2608.25805"]
def SubspaceCrossCutLogEnergyLowerBound : Prop :=
  ∀ (s : ℕ) (U : Submodule ℝ (Fin s → ℝ)) (H : Fin s → Fin s → ℝ),
    2 ≤ Module.finrank ℝ U →
    (∀ a b, H a b = H b a) →
    (∀ α ∈ U, (∃ a, 0 < α a) → (∃ b, α b < 0) →
      0 ≤ ∑ a : Fin s, ∑ b : Fin s, max 0 (α a) * max 0 (-α b) * H a b) →
    (Module.finrank ℝ U : ℝ) * ((Module.finrank ℝ U : ℝ) - 1) ≤
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, Real.exp (H a b)

theorem subspaceCrossCutLogEnergyLowerBound_proved : SubspaceCrossCutLogEnergyLowerBound :=
  fun _ U H _ hH_symm hstar => subspace_crosscut_log_energy_lower_bound U H hH_symm hstar

/-! ## Open next questions in the vein -/

/-- **Non-asymptotic (finite-scale) orthoplex lower bound**:
Does `minSoftPackingEnergy (n + k) n t` remain at or above its asymptotic limit `4 * k * (k - 1)`
for every finite `t > 0` throughout the orthoplex-bound range `2 ≤ k ≤ n`?
(Known at `k = n` via Cohn–Kumar universal optimality of the cross-polytope; open for `2 ≤ k < n`.) -/
@[open_question, search_keys "2608.25805" "Zlatanov" "finite SNR"]
def FiniteScaleOrthoplexInfLowerBound : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n → ∀ t : ℝ, 0 < t →
    4 * (k : ℝ) * ((k : ℝ) - 1) ≤ minSoftPackingEnergy (n + k) n t

end TruthMines.SphericalSoftPacking
