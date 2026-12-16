# Hadamard orders with boundedly many doublings

Status: open

**Target.** Prove an absolute constant e suffices for a real sign Hadamard matrix of order 2^e q for every positive odd q. This would give bounded gaps and positive density, and e = 2 would prove the Hadamard conjecture.

**Prior art (source inspection).** [Kolpakov](https://hexagonmath.org/2612.00445v3) gives O(3^(log* q)), [Kline](https://hexagonmath.org/2612.00583v1) O(2^(log* q)) using Dirichlet GRH and shows a limitation on charging each summand separately. [Young](https://arxiv.org/abs/2612.12372) gives n−O(n^(3/4)) orthogonal rows at every multiple of four. The openai/math catalog §179 concerns circulant matrices. No overlap in the 41 statements, active claims or PRs found.

**Plan (unverified).** Look for bounded-width local polynomial frames whose Gram identities lift through arbitrary binary digits. Use auxiliary-polynomial elimination and valued-lattice lifting from Alpöge–Anonymous–Claude as models to control integrality and coefficient support. Need share width between summands or avoid the charged binary recursion.
