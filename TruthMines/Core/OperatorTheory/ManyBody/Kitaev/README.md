# The initialized five-local unary history Hamiltonian

The target is the initialized endpoint of the physical unary-clock construction,
not the abstract path Hamiltonian on the legal times only. The clock has T qubits
for a T-gate circuit, and the Hamiltonian acts on the full tensor-product basis
of the clock and data qubits.

## Statement and scope

Import `TruthMines.Core.OperatorTheory.ManyBody.Kitaev.EndpointSpectrum`. The main
Lean theorem is `Kitaev.initializedEndpoint`; `Kitaev.endpoint_eigenvalue_gap`
also states the bound for Mathlib's Hermitian eigenvalues.

For an arbitrary finite circuit with T ≥ 1 and local unitary gates on at most two
data qubits, the endpoint is a sum of positive semidefinite operators supported on
at most five qubits each. Its normalized zero-energy history spans the entire
kernel. Every vector orthogonal to that history has Rayleigh energy at least
its squared norm divided by 4(T + 1)². All statements use native complex matrices
and finite product bases; each gate and Hamiltonian term is lifted by the identity
on the spectator qubits. There is no promise about input acceptance or restriction
of the spectrum to an assumed legal-clock subspace.

The original construction is the H_final endpoint in Sections 3.1 and 4.1 of
[Aharonov, van Dam, Kempe, Landau, Lloyd, and Regev, *Adiabatic Quantum Computation Is Equivalent to Standard Quantum Computation*](https://arxiv.org/abs/quant-ph/0405098)
([SIAM Review version](https://doi.org/10.1137/080734479)). The formal normalization
puts a factor one half on the propagation terms. T = 1 uses the corresponding
single-clock-bit transition. This is not the theorem about the gap along the whole
adiabatic interpolation.

For arbitrary witness amplitudes, selected initialized ancillas, and a final
output test, see the [physical verifier reduction](Verifier.md).

The [Kempe–Regev construction](KempeRegev/README.md) obtains genuine
three-qubit terms by using unguarded propagation and an explicit
clock penalty for the resulting legal–illegal couplings.

## Proof

1. A legal word has no adjacent 01, so it is uniquely a prefix of ones followed
   by zeros. Each illegal word pays at least one clock penalty. A guarded update
   changes 100 to 110 and never crosses between legal and illegal words. At an end
   of the clock register, omit the absent guard bit.
2. The propagation term is one half of D†D, with D reading the lower amplitude
   minus the upper amplitude transported by the inverse gate on the data. The
   guard uses at most three clock sites, and D uses at most two data sites.
   Extending by identity commutes with taking the Gram matrix. The diagonal clock
   and input penalties each have support at most two.
3. On the legal words, use the adjoint of the cumulative circuit unitary to put
   every data slice in the same frame. The contribution is at least half the sum
   of squared consecutive increments plus the squared initial amplitudes outside
   the all-zero input. The orthogonal complement of the history gives a mean-zero
   all-zero-input coordinate. Bound all its differences by telescoping and
   Cauchy–Schwarz, and for the remaining coordinates use the time-zero pin.
   If N = T + 1, the legal squared mass is at most
   N(2 × initial penalty + 2T × squared increments).
   The illegal squared mass is bounded by the clock penalty. Combining the three
   estimates yields the stated full-space Rayleigh bound.
4. The constructed history is normalized and is annihilated by each term.
   Subtract a vector's orthogonal projection onto the history. The Rayleigh bound
   on the remainder proves that there is no additional zero eigenvector.

## Related formalization

[Cslib Frontier's KitaevSpectral module](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Quantum/KitaevSpectral.html)
proves the geometrical lemma and a clock-path spectral estimate for histories
indexed by the legal times. It does not construct the physical unary register,
its local support, or the initialized endpoint on the full binary clock basis.
The contribution here is that construction and its whole-space estimate, not
a new abstract path-Laplacian theorem or a new mathematical claim of priority.
