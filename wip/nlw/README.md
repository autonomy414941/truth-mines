# Crossing the light cone with moving angular waves, d = 3, p = 7 (numerical tests, work in progress)

Uncertified double precision computations. Nothing here proves blowup or regularity.
The conditions tested on the trapped surface are necessary, not sufficient: at fixed p the flux gap rules out waves of small slope (see the problem card).

One-phase limit of `u_tt - Δu + u^p = 0`: the phase θ solves `∂_μ(h^(2α) ∂^μ θ) = 0`, `h^2 = θ_t^2 - |∇θ|^2`, `α = 2/(p-1)`.
Coordinates inside the backward cone of the blowup point (`t' = T-t`, `V = t'+x3`): `τ = -ln V`, `W = 2 x_perp/V`, `X = (t'-x3)/V - |x_perp|^2/V^2`; the cone is `X = 0`.

| File | Content |
|---|---|
| `check_model.py` | wave operator in these coordinates (with `W = x_perp/V` the transverse Laplacian has weight 1 against 4) |
| `check_E.py` | explicit form of the phase equation against its Euler-Lagrange expression |
| `horizon.py` | equations on the trapped acoustic surface `X = B(τ,W)`, one or two lattice directions |
| `opt.py` | the same with θ_X eliminated; Newton solver used below (its optimiser is weak, do not use its maxima) |
| `scaling.py` | λ = e2 A^2 + e3 A^3 for three waves k1, k2, k1+k2 of scale K and slope A |
| `phase.py`, `cond2_b.py` | triples with λ = 1 (first condition) and bounded θ_XX on the surface (second condition) |
| `c2speed.py` | control for the second condition: without waves, and with one wave |
| `strength.py` | flux gap and best λ/K of random triples for several p |
| `shift.py`, `check_quad.py` | mean flow with one long wave (quasi-linear model) and a check of its second order means |
| `full_search.py` | least squares search for travelling patterns on 0 <= X < oo; no positive control yet |
| `limit_search.py`, `cross.py` | the same search for the limit p -> infinity (finds only radial states) and the solver it uses |
| `conv.py` | grid check of the cases stored in `hits_*.npy` |

Run from this directory, for example `python3 conv.py hits_K800.npy 800 0 40` or `python3 phase.py 0.3333333333 11 46 800 9` (alpha, seed, seconds, K, grid).
Use odd grids only.
