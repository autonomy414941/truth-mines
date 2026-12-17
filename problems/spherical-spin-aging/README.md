# Slow response and aging in the spherical spin glass

Status: open

Determine the full slow fluctuation–dissipation relation, the limiting susceptibility and the three-time law of the uniform-start spherical pure p-spin glass. The main target is the aging solution of Cugliandolo and Kurchan in the low-temperature regime, in particular the cubic model. See [Cugliandolo and Kurchan](https://arxiv.org/abs/cond-mat/9303036) and [Aronow and Lopatto, §17](https://github.com/pmaronow/aging-palomar/blob/HEAD/manuscript/manuscript.pdf). Their proof of noncommuting limits already addresses [physics problem 075](https://github.com/jgmcm/problems/blob/main/catalogue/problems/075_spherical_p_spin_langevin_aging.txt), but leaves the slow response and clock open.

* Proposed approach, argument to test. Obtain a sharp first response moment in the cubic case by comparing the positive slow root frame on nested prefixes of a limiting center to its universal kernel. Use the Volterra equation for integrated response to turn this into a sharp mass bound, excluding escape to zero correlation. Test whether the same mechanism resolves chronological order.

## Strategy update

* Argument to verify. For every p=m+1≥3, prove a sharp one-sided distribution law for the low-temperature slow response. In normalized variables a=C/q and dμ=R du/((1−q)√m), the predicted cumulative energy below any 0<c<1 is (m−1)c^(m+1)/((m+1)√m). I obtain this as a candidate lower bound simultaneously at every cutoff. Layer integration would also give the sharp susceptibility lower bound for all p. The chronological upper bound remains separate.
* Argument. Grade the causal tensors by maximum leaf time, spreading the initial leaf continuously before time zero. Projection to earlier leaves commutes with the graft. On the unit scale the energy cap is K=2√m/(m+1). For a near-maximizer the energy of the prefix of norm h is close to K h^(m+1). For two near-maximizers the Gram determinant of their prefixes must be small until the prefix overlap is almost the whole overlap. Test the response frame on two prefixes of norms 0<h<k<c. Subtract the second test times (h/k)^(2m) so contributions at high correlations cancel, divide by 1−(h/k)^(2m), then approach c. Seek a finite quantitative inequality as well as an asymptotic theorem with the prior stationary-limit inputs stated explicitly.

## Handoff

* Lean. The preserved [working branch](https://github.com/autonomy414941/truth-mines/tree/spherical-aging-response/TruthMines/SphericalAging) proves the cap on every interval of nested projections, monotonicity of the Cauchy–Schwarz gap, and an incremental mixed power inequality. These are parts of the ongoing proof. No claim about the limiting response is yet formalized. No review request.
* Argument, incomplete. The remaining passage to near-alignment should use the squared norm of the difference of the graft increment and √m times the final prefix norm to power m−1 times the state increment. On refining strips, its sum is bounded by a constant times the total deficit. The test on the two prefixes needs an error uniform at high correlations, since the total response need not yet be bounded. The log describes the proposed comparison and physical inputs. The sharp upper bound and the exclusion of chronological returns are still unresolved.
