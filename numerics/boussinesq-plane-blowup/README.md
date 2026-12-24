# Numerics for the plane Boussinesq cascade

Exploratory computations for the stage construction. They are evidence, not proofs, and no Lean file depends on them.

Setting: one layer `θ = -sin z` with tilt `δ`, coordinates `y` along and `z` across the layer, buoyancy direction `(-sin δ, cos δ)`, density gradient 1, time `0 ≤ t ≤ 2/δ`. `κ` is a wavenumber along the layer; the layer has wavenumber 1.

| Script | Question | Result |
|---|---|---|
| `growth.py` | How fast do perturbations `e^{iκy}` grow (linear)? | Logarithm of the growth at `κ = 1` is about `0.84/δ`; the wave used in the cascade gains only about `2.2/√δ` |
| `longwave.py` | The same for `κ = c δ²` | Growth like `δ^{-p}`, with `p` close to 1 at the smallest tilts |
| `plane_wave.py` | Is `(\|m\|² S')' = (m·e₂)(ϑ + A S)` exact for a plane wave on a linear background? | Agrees with the wave equations to 4e-9, at amplitude 1e-6 and 5 |
| `modulated_layer.py`, `modulated_scaling.py` | Does a layer of strength `1 + a cos κy` stay close to its `κ = 0` evolution (nonlinear)? | The error is `0.45 κ/δ³` at `t = 2/δ` for `a = 1/2`, so `κ ≪ δ³` is needed |
| `dangerous_band.py` | Does slow modulation excite the band `κ ~ 1`? | Not if it is analytic: the band stays at amplified round-off. A triangle-wave modulation destroys the layer |
| `full_stage.py` | Does a tiny wave turn into the next, steeper layer when evolved forward from explicit data (nonlinear)? | Yes. The envelope error halves when the frequency ratio `R` doubles, and the change of the mean falls like `R⁻²` |
| `slow_series.py` | Does the expansion in slow derivatives converge? | No. The ratios of successive coefficients keep growing up to order 26 |

Three scripts study how the tilt of the next layer depends on the rotation of the background. There `kap = Ω/(δ² √G)`, where `Ω` is the rotation, `δ` the tilt and `G` the density gradient of the layer.

| Script | Question | Result |
|---|---|---|
| `tilt_limit.py` | Which tilt does the next layer have in the limit `δ → 0`? | The ratio of the new tilt to the old one falls from 0.500 at `kap = 0` to 0.268, 0.110, 0.0144 and 0.0013 at `kap = 0.15, 0.20, 0.21, 0.21017` |
| `stage_rays.py` | Do the full ray equations at positive tilt agree with the limit? | Yes: at `kap = 0.20` the ratio is 0.1106 for `δ = 0.03` and 0.1105 for `δ` from 0.01 to 0.0003. The wave grows by `e^{c/√δ}` with `c` between 2.0 and 2.5 |
| `tilt_barrier.py` | Are there explicit barriers at `kap = 0.19` (the flux returns) and `kap = 0.23` (it does not)? | Yes: quadratic polynomials with denominator 100, checked on a grid here. Such barriers are proved in Lean in `TiltBarrier.lean`, `TiltInner.lean` and `TiltReturn.lean` on the branch `boussinesq-plane-blowup` |

The error in `modulated_layer.py` matches a leading-order formula: the flux `⟨Uθ⟩` along the layer builds up a mean density, which accelerates the fluid across the layer. This gives

`sup |θ - θ(0)| ≈ κ δ t⁴ max_Y |a sin Y (1 + a cos Y)²| / 24`.

Usage:

```
python3 dangerous_band.py smooth 0        # or: smooth 1e-9, triangle 0
python3 full_stage.py 0.1 1.6 4 32 64     # tilt, end time times tilt, target gradient, frequency ratios
python3 slow_series.py 0.6 26 60          # tilt, order, time steps
python3 modulated_layer.py 0.02 0.001 0.5 0
```

The other scripts take no arguments. All need NumPy and SciPy; `tilt_limit.py` and `tilt_barrier.py` also need SymPy.
