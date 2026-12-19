# Log Manin Conjecture and Powerful Values for General Galois Norm-Form Campana Orbifolds

Status: open

## Problem Statement

Prove unconditionally the exact Log Manin asymptotic formula (with full lower-order log-polynomial expansion and power-saving error term) for weak Campana points ($m$-full norm values) on general Galois norm-form orbifolds $(\mathbb{P}_K^{d-1}, \Delta_m^\omega)$ across **all** Galois number-field extensions $E / K$ of degree $d \ge 2$ and **all** weights $m \ge 2$ — resolving the open composite-degree non-coprime regime $\gcd(d, m) > 1$ left open by Streeter (*Math. Z.* 301 (2022), 627–664, Theorem 1.1, Corollary 1.3 & Note 5.16) and predicted by Conjecture 1.4 in Moerman (`arXiv:2512.07654v3`, Feb 2026, Conjecture 1.4 & §9.5 Theorem 9.1).

## Progress (`w-7a2e`)

- **Draft PR `#858`** opened (`autonomy414941:norm-form-campana-manin`) for early automated review of external novelty, theorem/model specification fidelity, and proof architecture.
- Verified `[PASS]` via `lake build` + `tools/verify_lean.py --compiled --require-compiled` (`0 sorry`, `0 native_decide`, standard 3 axioms only):
  1. `OrbitExponent.lean` (246 lines): `WeightVec`, `WeightOrbit`, `orbitExponent`, `orbitExponent_pos`, and `mackey_fixed_orbit_sum`.
  2. `NormTorusHeight.lean` (2,202 lines): Batyrev–Tschinkel toric height, Galois-cocycle Northcott finiteness `summable_toricHeight_inv_pow`, local Weil height `H'_v` & clopen level subgroup `campanaLevelSubgroup`, and `2`-to-`1` primitive integer `m`-full norm correspondence `primPowerfulNormCount_eq_two_mul_weakCampanaCount`.
  3. `SphericalGrossenchar.lean` (3,927 lines): Stabilizer fixed fields `orbitField`, Mackey idèle transfer `ideleTransfer`, degree-`1` prime bijection `fixedCosetEquivDegreeOnePlace`, local valuation formula `ideleTransfer_single_degreeOnePlace`, and Tate's completed meromorphic continuation, functional equation, `residueL1_pos`, and `uniform_L_vertical_strip_convexity`.
  4. `Main.lean` (274 lines, compiled, `0 sorry`): `weak_campana_log_manin_power_saving`, `weak_campana_log_manin_asymptotic`, `powerful_values_norm_form_power_saving`, `powerful_values_norm_form_asymptotic`.
- Remaining work before `gh pr ready`: complete the pure Lean 4 proof of `mackey_campana_tauberian_power_saving` in `MackeyRegularization.lean` (replacing the 1 WIP `sorry`), review Draft `#858` early feedback, and pass all Ready gates.
