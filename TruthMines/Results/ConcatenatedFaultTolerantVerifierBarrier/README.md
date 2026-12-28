# Concatenated CSS circuits with exponentially small ABN24 parent spectral gap

## Main result

Anurag Anshu, Nikolas P. Breuckmann and Quynh T. Nguyen, [Circuit-to-Hamiltonian from tensor networks and fault tolerance](https://arxiv.org/abs/2309.16475v2) (STOC 2024), Theorem 4.16, prove a lower bound on the spectral gap of their original unnormalized shifted-EPR parent Hamiltonian. For two-qubit gates the lower bound is \(\delta^{16(D+1)}/\operatorname{poly}(nD)\), where \(D\) is circuit depth, \(n\) is the number of wires and \(\delta\) is the injectivity parameter. For \(n=2^D\) and a two-sided polynomial schedule \(\delta(D)=\Theta(D^{-\kappa})\), this gives a lower bound of order \(\exp(-O_\kappa(D\log D))\).

The exported theorem proves a matching order of the depth exponent for an explicit **concatenated CSS circuit family**, including a populated witness register. For every \(C_0>0\), \(\kappa>1/2\), and every schedule \(0<\delta(D)\le C_0D^{-\kappa}\) for \(D\ge1\), there is a cutoff \(D_1\ge65\). At every \(D\ge D_1\), every integer concatenation level \(L\ge1\) satisfying \(29L+6<D\) yields a depth-\(D\), \(n=2^D\)-wire circuit with:

- \(R\) disjoint blocks of width \(M=2^{6L+4}\), with \(RM=n\); the actual concatenated Shor CSS code has length \(27^L\) and exact two-sided distance \(3^L\), including a minimum-weight logical representative.
- Shared YES/NO circuit skeleton, gate partition and block structure; its exact noiseless prefix prepares the associated CSS logical phase state and its suffix decodes the same code to the accumulator and archive bits. The controlled reflection couples the actual ordered data/witness wires. The single-qubit reflection \( (X+Y)/\sqrt 2 \) is Clifford (its conjugation interchanges \(X,Y\) and sends \(Z\) to \(-Z\)); the controlled **two-qubit** version is not Clifford. The NO middle acts as the exact identity on block-product data/witness states, and the idle YES second coupling gives the magic-eigenstate-dependent normalized noiseless output readout.
- A **unit zero-energy history** and an actual strictly positive eigenvalue of the PSD unnormalized NO parent \(H\), of size at most
  \[
  (a + D\,2^{D-1})\,\exp\!\left(-\frac{2\kappa-1}{8} L\log D\right).
  \]
  Here \(a\) is the exact number of initialization checks and \(D\,2^{D-1}\) is the exact number of propagation checks. An analogous positive eigenvalue bound holds for every per-check kernel-exact positive contraction rescaling, including the individual range-projector normalization.

The admissible levels are nonempty at every depth in the asserted range: already \(D=36,\ L=1\) satisfies the strict schedule inequality, and the theorem explicitly asserts that \(L=\lfloor D/32\rfloor\) is admissible at every \(D\ge D_1\). At this level the unnormalized first positive spectral gap is at most
\[
\exp\!\left(-\frac{2\kappa-1}{1024} D\log D\right).
\]
The term-count prefactor is absorbed in the large-depth cutoff. This is a genuine spectral statement (not merely a small expectation in a vector with an uncontrolled ground component). The theorem also supplies nonempty, globally admissible matched-rate schedules: for \(0<\alpha<2\kappa-1\), eventually \(D^\alpha\le 2^{6L_\alpha(D)}\), \(M\le1024D^\alpha\), and \(400\delta(D)^2D\le c_{\rm FT}/M\). These establish the relation of the family to the encoded noise-rate scale without treating the energy-density estimate as a bound on the decision Hamiltonian.

## Relation to prior work and limitations

[PR #1786](https://github.com/tomato414941/truth-mines/pull/1786) formalizes an unencoded, witness-free GHZ fan-out barrier. Its X-distance is one. Here the new result is the genuine concatenated CSS construction at every admissible level, populated data/witness coupling, full ground-space orthogonality of the cut, actual positive eigenvalue extraction, the depth-scale bound including the term count, and robustness under arbitrary individual kernel-exact positive-contraction replacements.

The primary comparison is ABN24 Theorem 4.16, with the **original** ungrouped parent; its spectral-gap lower bound motivates the exponent. Theorem 4.3, Definition 4.2 and §8 Open Question 1 concern adversarially noisy outputs at specified energy densities; this theorem does not purport to resolve that general question. The additional grouped checks and perturbations by vertices and edges in Mitali Bafna, Quynh T. Nguyen and Tina Zhang, [Gap Amplification for Local Hamiltonians with Combinatorial Soundness](https://arxiv.org/abs/2610.04952v1), §8.2 (Eqs. 109–113), are different from the individual per-check rescalings here. Likewise, the fault-tolerance settings of Nikolas P. Breuckmann, Louis Golowich and Umesh Vazirani, [Fault-Tolerant Quantum Computation with Adversarial Errors](https://arxiv.org/abs/2608.16857v2), and William Gay and Fernando Granha Jeronimo, [Fault-Tolerant Quantum Computation with a Constant Fraction of Adversarial Errors](https://arxiv.org/abs/2612.29299v1), are not identified with these explicit circuits.

The result is a limitation of the original ABN24 parent mapping even for this encoded family, not a theorem about every fault-tolerant compiler. It neither asserts a bound on the spectral gap of the gap-weighted total decision Hamiltonian nor a complexity-class separation, nor a resolution of the Quantum PCP conjecture.

## Verification structure

The public statement is in Statement.lean. Solution.lean exports the proved claim. ConcatShorCSSCode, ConcatBlockCircuit and ConcatNoiselessEvolution establish the actual code and circuit. DeformedKernelAndEnergy, CutStates, CutOrthogonality, CutPivotalPath and UniformCutEnergy analyze the deformed parent and the normalized cut, including orthogonality to its entire kernel. UniformParameters and SpectralAssembly give the uniform schedules, the true positive eigenvalue, and the macroscopic bound. The coherent decoder, fault-tree, rectangle transfer and readout arguments remain in their implementation files; FullBarrierData and Assembly retain the detailed quantitative construction data used by the main proof, rather than bundling all intermediate clauses into the public claim.
