# Verification and review

## Reproduction

Run the two commands in this directory with Python 3. Both use only the standard library and raise exceptions on failed checks, including under optimization.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

The first verifier passes 495 exact rational checks for ring lengths 4 through 12. It evaluates finite characteristic polynomials at enough distinct rational arguments to determine them, and tests Green function identities for tridiagonal and one-sided symbols. Three deliberate mutations to the pin factor, the stride-two parity formula and the sign of a Green function each caused this verifier to fail.

The second verifier passes 58 exact checks, including 32 negative controls. It constructs the directed rings entry by entry and recovers entire characteristic polynomials from traces of matrix powers using Newton identities. It tests the open path, the isolated pin, the parity of a cut stride-two ring, two diagonal defects in a one-way ring and the repeated roots of the half-chain recurrence. Three separate mutations of this program changed the pin, restored the severed bond, and changed the repeated root, respectively. Each failed at the corresponding positive check.

These finite calculations check examples and signs. The assertions for arbitrary bandwidth, defect size and ring length follow from the proofs in the manuscript.

## Independent review

Claude Opus 5.5 produced the trace-based verifier in two sessions without seeing the author's verifier or manuscript. The first draft modeled both directions of the stride-two walk. A second specification fixed the forward orientation; that draft used a zero pin. The final program combines the directed cut and nonzero pin from these drafts, constructs the defect on the full ring, and checks the boundary equation at the first site.

A separate manuscript referee requested the original quantifiers in BEL (1), (2) and 7.1–7.4 and an explicit explanation that the coefficients in the finite exponential sum are independent of the ring length. The revision gives the source statements and constructs the coefficients as a fixed polynomial in the inverse branches raised to the ring length. A second mathematical reader accepted the proof, including the degenerate symbols, bounded regions, phase cancellations and repeated-root half-chain, without access to the primary-source pages.

A further read-only Opus referee compared the revised manuscript and the trace-based code directly with BEL's pages 2, 3, 20 and 22. The referee accepted the mathematics and verified the indexing of the original circulant, both source equations, the phase-group argument and the reflected half-chain at its first site. The final text records two source distinctions suggested in that review. The finite alternative in 7.2 can occur even for the empty defect, and the interior discrepancy in 7.4 persists if both sides are given the same boundary. The attribution of Klausen's question was checked separately against the author lists of arXiv versions one and three.

One independent attempt interpreted the target as a half-line Toeplitz operator and cited its boundary bound state as a counterexample. That comparison uses different infinite operators for the target and the periodic approximation. In the stated bilateral problem, even a single cut of the forward shift can fill the disk. The manuscript specifies the bilateral shift in its first sentence.

A manuscript-blind session recovered algebraicity of the compressed resolvent, the tridiagonal triangularity argument, and a different interior-outlier construction using a directed shift with a cut and a diagonal defect. It left the general one-site question open. A focused blind derivation then recovered the logarithmic derivative of the product of the inside roots, including the extra rational factor for a symbol regular at zero. Its illustrative closing sentence gives the wrong value for the unperturbed forward shift outside the unit circle. There the Green function is \(-1/\lambda\), as follows directly by a geometric series. The proof of the logarithmic-derivative lemma and the signed-stride controls use the correct convention.

Two further manuscript-blind sessions reconstructed the implications separately. For sufficiency, the reader identified every subsequential weak limit by equality of logarithmic potentials almost everywhere, using the zero planar area of the Laurent polynomial's symbol curve. It identified the Hausdorff limit as the union of that curve and the isolated defect eigenvalues. For necessity, the reader independently grouped inverse-root monomials by their constant unit-modulus ratios and used a Vandermonde matrix and recurrence on their phase torus to obtain a zero-free disk along a subsequence. Its intermediate weighted roots-of-unity identity had an extra power of the pole, and it used a single common denominator without proving that it cleared the determinant. The manuscript uses the unweighted logarithmic derivative of the polynomial of the roots of unity and raises the common denominator to the size of the defect block. The source-based referee verified both steps.
