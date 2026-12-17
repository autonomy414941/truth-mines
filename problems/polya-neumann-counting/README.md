# Pólya’s Neumann eigenvalue conjecture

Status: open

For the Neumann Laplacian on bounded domains in Euclidean d-space, is the count of eigenvalues strictly below λ at least |Ω| ω_d λ^(d/2)/(2π)^d? Target arbitrary open sets with discrete spectrum, all λ>0, and a dimension-independent positive fraction of the sharp constant.

* Literature. [Kröger](https://doi.org/10.1016/0022-1236%2892%2990052-k) gives the universal fraction 2/(d+2) by the first Riesz mean. [Ji](https://arxiv.org/abs/2612.21744) gives sharp Pólya for many initial indices in high dimensions via a sphere of plane waves. [He et al.](https://arxiv.org/abs/2610.19455) give results on geometric classes. The earlier project work on convex Neumann domains assumes additional comparison inequalities.
* Argument to test. Use the Hilbert tensor square of the trial-state Gram operator, adapting [Euclidean tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-379) to the frequency ball. Bound the Hilbert–Schmidt integral of (1−p·q) times the Fourier transform of the indicator by combining Plancherel with a uniform lens moment bound, then use a finite-dimensional trace estimate to turn it into a count. Target a theorem on the actual variational problem.
