# Exact multiplicity ten in degree 20: audit checkpoint

This is a research backup, not a submitted claim, and not a solution of the degree-20 Casas–Alvero conjecture. The numerical modules support the exact multiplicity-ten exclusion in characteristic zero, including arbitrary 19-adic ramification. The argument is not Lean verified and the valuation proof has not yet received independent audit.

Run with Python 3.11 or later and SymPy 1.12:

    sh verify_all.sh

The included numerical replay passed all 15 modules. The scripts generate the Hasse expressions from the root allocations. The two-variable leaves use exact integer resultants and explicit checks in characteristic 101 or another listed prime. The digit checks use exact quotient-ring arithmetic and field Gaussian elimination. The finite point covers use polynomial factorization and Gröbner bases. Treat the execution as a reproducibility check, not a proof of the mathematical reduction to these scripts.

See PROOF-MAP.md for the current proof organization. Corrections to its early working narrative: both m=1 higher-digit boundary systems (181 and 397) are unit ideals with the correct scale factor on the top term; the simple exterior 111 case C=0 has one extra residue point which is rejected by the first affine correction, not by an empty residue set. The current regenerated scripts implement these corrections.

Next: integrate the valuation argument with the generated coverage data and have a non-author replay and audit both.
