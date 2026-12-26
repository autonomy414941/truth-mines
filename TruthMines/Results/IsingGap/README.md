# Coupling Monotonicity of the Ising Heat-Bath Spectral Gap (`TruthMines.Results.IsingGap`)

Pure-kernel Lean 4 formalization of single-bond monotonicity of the rate-one-per-site zero-field ferromagnetic Ising heat-bath spectral gap (`gap`), addressing Peres's conjecture (Nacu, *Glauber dynamics on the cycle is monotone*, Conjecture 2) in two regimes:

1. **Uniform high-temperature backgrounds (`Weak J`)** (`Monotonicity.lean`): for every finite ferromagnetic background `J` with maximum row sum of `tanh J` at most `1 / 1024`, strengthening any single bond `{i, j}` from `s` to `t ≥ s ≥ 0` never accelerates relaxation (`gap_antitone`), satisfies the quantitative drop bound (`gap_drop`), and is strictly decreasing when the background is connected (`gap_strictAnti`).
2. **Unconditional maximum-degree-two backgrounds (`MaxDegTwo J`)** (`DegreeTwoMono.lean`): strengthening any single ferromagnetic bond never accelerates relaxation on any finite ferromagnetic background of maximum degree at most `2`, with no weak-coupling, graph-size, or degree-preservation restriction (`gap_antitone_maxDegTwo`).

## Package Layout

- [`Statement.lean`](Statement.lean): defines the Ising spin-cube, ferromagnetic bond weights (`Ferromagnetic`), Gibbs pairing, heat-bath `generator`, variational spectral `gap`, slow modes (`Slow`), `Weak`, `MaxDegTwo`, `strengthen`, and the four claims `Claim.gap_drop`, `Claim.gap_antitone`, `Claim.gap_strictAnti`, and `Claim.gap_antitone_maxDegTwo`.
- [`Solution.lean`](Solution.lean): exports the proved public theorems `gap_drop`, `gap_antitone`, `gap_strictAnti`, and `gap_antitone_maxDegTwo`.
- Supporting proof modules (`Cube.lean` through `Monotonicity.lean` and `DegreeTwoLocal.lean` through `DegreeTwoMono.lean`) prove the Walsh-Fourier moment estimates, slow-mode existence, bond interpolation, and degree-two cycle reductions.
