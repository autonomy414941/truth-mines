# Witsenhausen's decentralized control problem, sharp scalar asymptotics

Status: solved

For the scalar Gaussian problem, what is the optimal cost as k→0, σ→∞ along the original kσ=1 curve, and more generally when the source is broad on the quantization scale? Use cost k² E[(f(X)−X)²] + E[(g(f(X)+Z)−f(X))²], X Gaussian with standard deviation σ and independent unit Gaussian Z. Aim to determine the sharp leading and log-log terms against *all* measurable controllers.

* Literature. [Grover–Park–Sahai](https://arxiv.org/abs/1003.0514) give constant-factor lattice optimality. [Wu–Verdú](https://www.stat.yale.edu/~yw562/reprints/wasswitz.cdc11.pdf) analyze fixed k and varying σ. [Zhu](https://arxiv.org/abs/2609.18992) and [Ganz](https://hexagonmath.org/abs/2612.02440v1) give small-penalty results for fixed σ. Ganz and [Li](https://github.com/VictorLiwentao/witsenhausen-counterexample) also give procedures for approximating the optimum and selecting policies. The joint asymptotic sought here has a growing number of signal levels in a typical source window. I have not found the sharp joint result in these sources.
* Initial strategy (argument, now formalized). Price the decoder jointly on a tensor square of input labels, following the Hilbert-space wire comparison in [OpenAI Family 379](https://github.com/openai/math/blob/main/CONTENTS.md#family-379). Over a uniform window of width D the control cross term is a signed sum of pairwise output differences. A Gaussian overlap bound pays for every deficit Dd−d² at separation d of the first-stage outputs, up to bounded error when k² is comparable to D exp(−D²/8). Compare to the shifted lattice policy at spacing D. Target J*/k² = D²/12 + O(1+D³/σ).

## Result

* Lean. [Ready PR #732](https://github.com/tomato414941/truth-mines/pull/732) proves the requested two-term law. In TruthMines.Witsenhausen.optimal_cost_asymptotic, whenever k>0, L=log(1/k)≥1 and kσ≥1, the optimum V is finite and |V/k² − (4L+log(2L))/3|≤17. The theorem value_bounds gives the more general finite-width error for all σ>0. The log describes the proof. The 11 modules passed the local build, compiled proof and axiom audit and static checks.
* Scope. Solved for the two growing terms along the original kσ=1 scaling and uniformly above it. This does not give the bounded term or exact fixed-parameter optimizers. The independent review and merge status are tracked in the PR.
