# Verification record

The proof establishes the infinite-volume statements. Both programs check finite identities and counterexamples to weaker tests using exact arithmetic. They require only the Python standard library.

## Local replay

The phase-projection verifier uses a binary marked word carrying the entangled block proportional to \(3|00\rangle+4|11\rangle\) in the Fourier eigenbasis. At length 18 it checks every one of the 36 phases, compares the full local density matrix with the translated-packet mixture, and tests stationarity, global Fourier invariance and survival of the block's off-diagonal entry. It rejects periodic markers, an incompatible central character and the shift with the seam twist removed. A Gaussian-integer four-digit Fourier transform checks the parity square, the imaginary primitive eigenvalue and the Fourier-sign control. It checks twisted orbit closure in all 28 phases at length seven.

For the binary pair bound, the open-chain formula at 16 sites gives \(\csc(\pi/34)-1\). Rational alternating-series estimates give the upper bound \(214352191/322077135<2/3\) on its value divided by 15. This excludes the proposed stay probability \(5/6\) at one finite level. The untwirled diagonal correlation would allow one. The exact infinite-volume endpoints use the Riemann sum and the sector realization in the proof.

## Mathematical review

In an independent text-only manuscript session, Claude Opus 5.5 returned **ACCEPT** on the realization, the two cylinder identifications, the quantitative finite relaxations and the sharp binary range. It independently obtained the even- and odd-length open-chain positive-energy sums and checked the normalization of the hopping term. It recommended making the symbolic finite-resolution convention and the seam's action on tensor factors explicit. These clarifications are included in the manuscript. The reviewer evaluated the mathematics; we executed the verifiers separately.

A separate blind session of Claude Opus 5.5 received only the model and the proposed classification and pair endpoints. It derived necessity from the exact twist, proposed an independent realization using random product markers and charge projections, and recovered the pair extremum from the energy of the hopping chain on each residue class. It identified the need to control the norm of the projection, to treat the seam with the correct Fourier orientation, and to state the pair result for limits at each fixed lag. In the proof here the disjoint marker conflicts make the cross terms exactly zero, and the central charge is set before projection. Its extra proposed extensions are not needed for the proof.

## Independent integer replay and final review

A clean-room Claude session implemented the binary seam identity and the open-chain hopping identity from the model definitions, without reading the manuscript or the first verifier. The program constructs the unnormalized shift as an integer matrix, compares its powers to signed Walsh transforms and checks that two distinct digits retain their chronological order across the seam. It constructs the hopping matrix in each particle-number sector separately from the alternating exterior action. Closing the path introduces a parity sign, providing a negative control. The independent program passed 100 checks for one through five sites.

Both delivered programs ran under `python3 -E -B -O`; AST inspection found zero assert statements. Removing the seam sign from the first verifier or removing the permutation sign from the independent verifier caused the corresponding run to exit with an error even under optimization.

A separate final manuscript review by Claude Opus 5.5 covered both theorems and the finite-description corollary. The referee requested confirmation of the Blakaj–Wolf citation and of the checks under optimized Python. We resolved the attribution against the primary TeX: their nonsemialgebraicity theorem over the reals concerns full two-body density matrices. We supplied the source lines and the replay and mutation results to the referee, who returned **ACCEPT**. The referee checked the mathematical arguments directly and relied on our execution record for the scripts.
