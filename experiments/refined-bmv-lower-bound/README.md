# Refined BMV lower bound, case (3,3): three-cycle certificates

Exploratory scripts for the lower half of Open Quantum Problems 40 (Hägele, arXiv:2611.00129):
E_{3,3}: tr A^3B^3 + 2 Re tr A^2BAB^2 >= 3 tr (AB)^3 for A, B >= 0, which implies L_{3,3} via
Araki–Lieb–Thirring. Nothing here is formalized.

Paper result (proof in the problem card `refined-bmv-lower-bound` on the notes branch):
E_{3,3} holds in every dimension whenever A (or B) has at most three distinct eigenvalues.
The proof uses an explicit three-cycle Gram certificate.

- `verify_identities.py`: exact symbolic checks of the identities used in the proof, plus a
  rational spot-check of the bound Phi >= 2x (sympy).
- `certificate_three_values.py`: numerical check of the exact certificate identity in random dimensions.
- `per_spectrum_sdp.py`: per-spectrum SDP for the same certificate type with p >= 4 distinct
  eigenvalues. Feasible in all tests; a general explicit solution is the open step.
- `grid_kernel_sdp.py`: homogeneous-kernel version on geometric grids, with a discriminating
  false-inequality control.
- `cycle_identity_check.py`: the identity V + 2E - 3C = tr(ZAZ*B) + 4tr(ZZ*SBS) + (2/3)tr W^3.
