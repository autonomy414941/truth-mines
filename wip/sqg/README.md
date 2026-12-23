# Supercritical SQG: exploratory checks (work in progress, not for merge)

- `affine_closure.py`: random tests of the bound proved in `TruthMines/SupercriticalSQG/AffineClosure.lean`.
- `strip_linear.py`: linear stability of a smooth SQG filament with a flat plateau at its critical layer.
- `saddle_dns.py`: nonlinear inviscid SQG for that filament plus a small unstable mode; tracks deformation at the saddle.
  Runs used: `0.08 0.01 50 256 48 0.025` and `0.02 0.01 90 256 48 0.025`.
- `budget.py`: exponent bookkeeping for a filament cascade seeded in the datum, with dissipation.

The simulations are floating-point evidence only. None of this proves regularity or blowup.
