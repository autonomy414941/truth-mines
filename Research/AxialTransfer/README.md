# Horizon transfer from vacuum end data

The draft **axial.tex** proves a time-domain transfer formula for two bounded log-radius profiles, with an error estimate after any fixed number of log-time derivatives. The scalar radial equation allows each fixed angular momentum at least two. Sections 6–9 give the axial Schwarzschild normalization and a uniform lower bound for the linear comparison on generic data in the full weighted vacuum constraint space. The test covers every normalized real axial quadrupole, every boost in a given compact range and all masses in a given compact positive interval. **end-data.tex** is the earlier supporting draft on the exterior constraint solver and finite-time development.

The two channels have an exact leading cancellation kernel. The proof estimates the difference from the flat radial kernel after fixing its static normalization. For the nonrotating event horizon, the connection observable (shear) decays one power faster than the master variable. A gain threshold computed from the latter alone will generally be incorrect.

These are paper arguments for a linear comparison. No equality with the signal at an arbitrary nonlinear event or Cauchy horizon, no generic settlement theorem, and no complete proof of cosmic censorship are claimed. There is no new Lean statement or Result PR.

## Reproduction

- Run pdfLaTeX twice on each TeX source.
- Run `python3 check_axial.py` with SymPy for radial polynomials through order 16, the reconstruction and both null signs, constraint kernel, rank of the nine jet tests and the boost identities.
- Run `python3 numerical.py` with NumPy and a C++17 compiler. The script builds `evolve.cpp` in a temporary directory and runs two fourth-order time-domain grids. For each of three windows the four columns compare the displacement channel, velocity channel, constant velocity and a four-frequency input. The last value tests the signed cancellation of the first two. The early transient is retained for comparison. The grid does not implement a transfer function.

The checks test formulas and finite-time behavior. The analytical steps, including uniformity of the low-frequency estimates, require mathematical review.
