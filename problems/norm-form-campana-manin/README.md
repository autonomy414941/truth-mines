# Log Manin Conjecture and Powerful Values for General Galois Norm-Form Campana Orbifolds

Status: open

## Problem Statement

Prove unconditionally the exact Log Manin asymptotic formula (with full lower-order log-polynomial expansion and power-saving error term) for weak Campana points ($m$-full norm values) on general Galois norm-form orbifolds $(\mathbb{P}_K^{d-1}, \Delta_m^\omega)$ across **all** Galois number-field extensions $E / K$ of degree $d \ge 2$ and **all** weights $m \ge 2$ — resolving the open composite-degree non-coprime regime $\gcd(d, m) > 1$ left open by Streeter (*Math. Z.* 301 (2022), 627–664, Theorem 1.1, Corollary 1.3 & Note 5.16) and conditional on Conjecture 1.4 in Moerman (`arXiv:2512.07654v3`, Feb 2026, Conjecture 1.4 & Theorem 9.1).

## Progress (`w-7a2e`)

- External and internal prior-art checks complete (`computation`: `check_prior_art.py` across all 15 venues, zero overlaps; active claim on `norm-form-campana-manin`).
- `TruthMines/NormFormCampanaManin/OrbitExponent.lean` (`Lean` built & `verify_lean.py --compiled` passed on `fork/norm-form-campana-manin`, `0 sorry`, `0 native_decide`, standard 3 axioms only):
  - `WeightVec`, `WeightOrbit`, `orbitExponent`, `orbitExponent_pos`, `stabilizer_ne_top`, `card_stabilizer_dvd_gcd`.
  - Stars-and-bars count `card_weightVec` and unconditional reductions `orbitExponent_eq_streeter_of_coprime` and `orbitExponent_eq_streeter_of_prime`.
  - Composite non-coprime degree-4 Galois bifurcation `orbitExponent_bifurcation_deg_four` (`b(C_4, 2) = 3 ≠ 4 = b(V_4, 2)`).
  - Mackey `D`-fixed coset decomposition `mackey_fixed_orbit_sum`.
- Next modules in progress:
  1. `NormTorusHeight.lean`: Batyrev-Tschinkel toric height `localToricHeight`/`globalToricHeight`, local Weil height `localWeilHeight` via `Arith.Place.tensorEquiv`, compact open level subgroup `K_v`, Northcott finiteness via `Adele.summable_decay`, and 2-to-1 primitive integer `m`-full norm correspondence over `ℚ`.
  2. `SphericalGrossenchar.lean`: Spherical Hecke Grossencharacters on intermediate fixed fields `E^{H_o}`, non-principality of `K`-trivial pullbacks (`ψ_o = 1` or entire `L`), exact `Re(u) = -1/2` Gamma-ratio cancellation via `Gamma_add_one` + `Gamma_conj`, and `PhragmenLindelof.vertical_strip` convexity bound.
  3. `MackeyRegularization.lean` & `Main.lean`: Idele transfer `Φ_o`, uniform Euler-product regularization across all Frobenius splitting types, toric Poisson summation via `Arith.Thesis.quotient_series`, positivity of Moerman's Brauer-Tamagawa constant, and rectangle residue contour shift (`Arith.Rectangle`) yielding the power-saving log-polynomial asymptotic.
