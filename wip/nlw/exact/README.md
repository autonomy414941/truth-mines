# The exact one-phase equation near the light cone, with a free growth exponent (d = 3, work in progress, uncertified)

Question, as in `../bl`: does the one-phase limit `d_mu(h^(2a) d^mu theta) = 0`, `a = 2/(p-1)`, have a flow that is smooth across the backward cone at p = 7, with growth exponent beta >= 1?
**Nothing here answers it.** No crossing with waves was found, and there is no positive control, so this is not evidence that none exists.

## Equation (checked symbolically at three random polynomials and points, `check_eq.py`)

Coordinates `tau = -ln V`, `W = 2 x_perp/V`, `X = U/V - |x_perp|^2/V^2` (cone X = 0), `U = T-t-x3`, `V = T-t+x3`. With `theta = V^eps (-1/eps + Theta)`, `beta = 1 - eps`,
`e = 1 + Theta_tau - eps Theta`, `m = -Theta_X`, `H = m(e - Xm) - |grad Theta|^2`, `y = e - 2Xm`:

    (a y^2 - 2 X H) m_X - 2 (H + a m y) m_tau - a m^2 e_tau + 4 a m grad Theta . grad Theta_tau + 4 a y grad Theta . grad m
      - 4 a grad Theta . Hess Theta . grad Theta + 2 H Lap Theta + (-2a + 2 eps (1+a)) H m + a (eps-1) y m^2 - 2 a eps m |grad Theta|^2 = 0

* Without waves the smooth crossing exists only for `beta = 2/(l + sqrt l)`, `l = 1 + 2a`: 0.676 (p = 7), 0.774 (11), 0.871 (21), 0.931 (41), 0.985 (201). Waves have to raise it to 1.
* Near the cone, `X = 1 + de xi`: `u_tau + Lap f - 2 u u_xi - g1 u - mu = 0`, `u = f_xi`, `mu de = (sqrt l/2)(eps_c - eps)`. The solver agrees with this to O(de) near X = 1 (`normal_form.py`: within about 5% for |xi| <= 2 at p = 201, much worse at |xi| >= 5).
* Counting (argument, not a proof): with frequency, wavenumbers and beta all prescribed there are more conditions than unknowns. Isolated solutions are expected for patterns periodic in tau with (omega, beta) free,
  and for travelling lattices with (omega, Kx, Ky) free at given beta. The runs in `../bl` prescribed everything, so their failure says nothing about existence.

## Programs (run from this directory; they import from `../bl`)

First `gcc -O3 -march=native -ffast-math -shared -fPIC -o kern.so kern.c`, then `export OPENBLAS_NUM_THREADS=1`.

| File | Content |
|---|---|
| `ex.py` | least-squares Newton solver: Fourier in tau and W, B-splines in X, residual on the full grid; free parameters among omega, eps, K or (Kx, Ky), a, wave amplitude |
| `check_eq.py`, `t_jac.py` to `t_jac4.py` | tests: equation, gradient, parameter columns, `J^T J` |
| `normal_form.py`, `planar_crossing.py`, `wavechk.py` | near-cone limit, smoothed crossing without waves, quality of the linear wave guess (its residual is 20 to 80% of `omega u'`, so it is only a guess) |
| `meang.py`, `linw.py`, `start.py`, `startt.py` | first guesses (mean flow, linear waves), reports, saving and loading |
| `run1.py`, `run2.py`, `ramp.py`, `rs.py` | searches (`run1.py` needs the patterns written by `pats.py a` and `pats.py b`); `rs.py` is the multi-start search with travelling lattices and prescribed wave amplitude |
| `planar_level.py` | residual of the wave-free flow on the grids of `rs.py`: the level to beat |
| `pats.py`, `ropt.py` | patterns for the high-frequency limit; `ropt.py` minimises the largest slope |

## Checks

* Gradient, parameter columns and `J^T J` agree with finite differences to 7 digits or better in both geometries. Exception: the column of `a` when the amplitude row is on (169299 against 169307); `a` is never free in that case.
* The smoothed crossing without waves converges at p = 201, 41, 21, 7 (eps = 0, smoothing 2 and 1: residual below 0.04).
* For eps != 0, `theta -> c theta` is a symmetry and theta = 0 is a trivial zero of the residual. Use `fix1` (fixes the scale at X = 1). Without it the residual drops for the wrong reason: one start at p = 7 seemed to reach 0.47,
  and the wave-free flow then reached 0.35 on the same grid.

* `identities.py`, `horizon_identity.py`: the averaged identities and the identity on the trapped surface (below) hold for arbitrary periodic fields up to a multiple of the equation, to 10 and 8 digits.

## Results (double precision, no error bounds)

**Exact identities** (by hand, and checked numerically as above). Means `<.>` over tau and W; `t = -ln X`, `Hc = X H`, `q = Xm`, `v^2 = X |grad Theta|^2`, eps = 0 in the first three:

    d/dt <Hc^a (e-2q)>   = <Hc^a (2q - a e)>
    d/dt <Hc^a e (e-2q)> = <Hc^a e (2q - a e)>
    d/dt <Hc^a (a q e - l q^2 + v^2)>/(1+a) = <Hc^a (q (2q - a e) - v^2)>
    on the trapped surface X = B(tau,W), any beta:  < (N/z) (L ln rho + beta) > = (2 - beta l) <N>

with `rho = -theta_X`, `N = H^a rho`, `z <= l^(-1/2)` and L the derivative along the sound rays of the surface (formulas in `horizon_identity.py`).
So the N/z-weighted mean of `L ln rho` is at most `-(1 + sqrt l)(beta - beta_rad)`: -0.742 at p = 7, beta = 1. The identities do not contradict a crossing.

**Search for a crossing with travelling lattices** (6 x 6 harmonics, wave amplitude prescribed at X = 1, (omega, Kx, Ky) free, `eps = eps_c - 0.03`):

| p | beta | finished starts | residual / residual of the wave-free flow on the same grid |
|---|---|---|---|
| 7 | 0.706 | 10 | 1.09 to 1.87 |
| 41 | 0.961 | 14 | 1.05 to 2.15 |

Every start ends above the wave-free level, so the waves never helped. Few starts, short runs, no positive control: this does not show that no crossing exists.

**Size of the waves** (`ropt.py`, high-frequency limit, local optimisation). The peak wave slope divided by the deficit mu may not exceed `q_s/(a/2 - q_s)`, `q_s = (1 - l^(-1/2))/2`, or theta stops being timelike (values at beta = 1):

| p | 7 | 9 | 11 | 13 | 15 | 21 | 41 | 201 |
|---|---|---|---|---|---|---|---|---|
| largest allowed | 2.1 | 2.8 | 3.4 | 4.1 | 4.8 | 6.8 | 13.4 | 67 |

Smallest value found among patterns whose waves all propagate at the trapped surface and form no shock before it (g = 1), by number of time harmonics:

| time harmonics | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 |
|---|---|---|---|---|---|---|---|---|
| hexagonal | 35 | 12.8 | 9.4 | 7.0 | 4.9 | 4.5 | 3.9 | 3.3 |
| square | 28 | 15.6 | 8.1 | 5.7 | 4.8 | 5.0 | 4.5 | 3.6 |

(2 to 6: best of kap^2 = 1 and 2; 7 to 10: kap^2 = 1 and one start only.) With 10 harmonics this fits p >= 11 and misses p = 7 by a factor 1.6 (2.8 if the limit is measured in the units of the near-cone equation, where it is 1.2).
The value still falls with the number of harmonics and shows no sign of levelling off. These are not lower bounds, and the high-frequency theory is used at the edge of its range, so p = 7 is **not** excluded. The only lower bound known here is 1 (flux balance).

Raw output: `results/`. `patterns_old_lattice.txt` was made before `../bl/lattice.py` could use shells with |a| > 8; this leaves out at most 3 of 75 waves with 6 harmonics and 2 of 90 with 8 (value 3.95 before, 3.94 after).

## What is missing

1. A positive control: one crossing with waves at a large power. The Choi-Lindblad theorem gives crossings for all large odd p, but its p0 is not computed, so p = 201 may still be too small. The runs `ramp.py`, `run1.py`, `run2.py` at p = 201 and 41 started from the high-frequency guess and always lost the waves.
2. After that, continuation in p down to 7, with beta or (omega, Kx, Ky) free.
