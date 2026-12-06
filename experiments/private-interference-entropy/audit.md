# Proof audit and exact checks

The reviewers were given separate questions in fresh sessions. Blind derivations received the channel and a mathematical problem, with no proof, manuscript or verifier output. Manuscript referees received the text to challenge. All verdicts below are model reviews.

## Independent derivation and substantive checks

- A blind Gemini derivation obtained the two private-noise entropy deficits by centering at each cloud and using one mean conditional covariance per sender per phase. It recovered zero loss for arbitrary cloud centers with Gaussian innovations. Its suggestion to retain individual cloud covariances under spectral domination led to the pooled-quantile comparison and the explicit cost for clipping excess private power.
- A separate blind Claude derivation recovered the per-phase Gaussian result, including full HK decoding, the choice of opposite spectral orders, and realification for improper Gaussian inputs. It identified the Gaussian reduction as prior work by Nair and Ng.
- A blind Claude derivation recovered the projection chain rule, bounded the residual term by complementary noise entropy, and constructed rare symmetric finite inputs approaching the bound. It also found the sharper fixed-rank extremum under a cap on the observed divergence. This improvement is equation (8).
- A blind Claude derivation of the arbitrary-code partition test recovered the finite-block weighted inequalities and the entropy charge for independent randomized encoders. It cautioned that reliability alone controls uncertainty about the intended message, while the interfering label may retain linear conditional entropy.
- A separate Claude referee returned **ACCEPT** on (8), its flash construction and rate clipping. It recommended making the projection orthogonal and distinguishing per-phase and averaged powers. The manuscript makes these explicit.
- Another Claude manuscript review returned **ACCEPT** on the averaged random-rank envelope and the converse for every codebook partition. It verified the perspective bounds with zero-rank phases, the variance assignment attaining the limiting envelope for prescribed rank laws, the four data-processing bounds for private randomized encoders, and the use of a single-user schedule after clipping.

An early full-manuscript review returned **REVISE** on presentation. It validated the entropy and matrix inequalities and requested a precise distinction between sharp entropy costs and rate gains, explicit identification of the complex Gaussian reference, and attribution of the Gaussian reduction. The revision also states the fixed-input meaning of the seven inequalities and the covariance-modulation Jensen gap. A separate manuscript referee returned **ACCEPT** on the fixed-rank proof, arbitrary-code necessary condition, and scalar perturbation test. It requested checking the quantifiers of the v14 preprint directly. Section 4 and Appendix A.1 were inspected in the primary PDF, and the assessment is restricted to the displayed single-phase scalar objective.

A fresh Claude rereading of the revised manuscript returned **ACCEPT** and confirmed the fixes, the averaged Gaussian reference, the union-level compact description, and the finite-block Fano term. A dedicated Claude referee returned **ACCEPT** on the pooled cloud-covariance comparison. It checked the signs of clipping at both receivers and that only the two budgets with intended private power incur the extra loss. Its clarification about rate weights is included in the proof.

The referee of the combined manuscript, including the cloud-dependent theorem, confirmed the proofs and requested **REVISE** for two attributions. We compared the determinant step with Fiedler’s equation (2) and the quantile step with Cambanis, Simons and Stout’s equation (9) and Theorem 1 in the original papers. The revised manuscript and primary-source comparisons received **ACCEPT** on final review.

## Exact arithmetic

Run the following commands from the experiment directory. Each verifier takes zero arguments, uses only the standard library and raises explicit failures under optimized Python.

~~~sh
python3 -E -B -O verify_spectral_schedule.py
python3 -E -B -O verify_private_projection.py
python3 -E -B -O verify_message_partitions.py
~~~

- The spectral check computes rational determinants by permutation expansion, compares all eight budgets at zero, weak and strong gain on rotated blocks, and exhausts 96 feasible couplings for four empirical marginal power distributions. It also checks cloud-spectrum stochastic domination despite a phase-local violation, and tests positive clipping costs at both receivers. Co-ordering the users gives strictly smaller budgets on the scalar test. In a separate mutation run, sorting both users increasingly produced the expected failure on a block budget.
- The projection check uses rational elimination on all coordinate projections of a Gram covariance. It tests the determinant quotient, the trace estimate, the equality spectra for concentrated power, the two branches of (8), and a mixture including zero and full rank. It also checks cloud centering and the scalar perturbation and derivative identities in the prior-work audit. Replacing the constrained optimizer by the isotropic split caused the envelope check to fail.
- The partition check constructs a discrete channel with independent messages and private encoder coins. It computes exponentiated joint entropies exactly from integer atom counts, checks all four source inequalities and all seven compact rate inequalities, and repeats for every pair of binary partitions of two three-message alphabets up to label complementation (16 pairs). Omitting the receiver uncertainty caused a source inequality to fail. This tests the distribution-free step of the proof.

The finite computations test identities, constants and failure cases. The determinant rearrangement for all dimensions, entropy bounds, and limiting constructions are proved in the manuscript. The sharpness claim concerns the entropy penalty. Realization of a rate pair strictly outside the coded Gaussian HK region remains open.
