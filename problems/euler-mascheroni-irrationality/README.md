# Irrationality of the Euler–Mascheroni constant

Status: parked

Is γ = lim (H_n − log n) irrational? Aim for a nonzero sequence of integer linear forms in 1, γ tending to zero.

**Prior art (source inspection).** [Sondow](https://arxiv.org/abs/math/0209070), [Sondow–Zlobin](https://arxiv.org/abs/math/0211075), [Kalisch et al.](https://arxiv.org/abs/2610.13919), [prime-log obstruction](https://hexagonmath.org/abs/2612.00134v2), [Zhang §4](https://aixiv.online/pdf/2612.01852). The prime-log count in the single Sondow kernel leaves open elimination across kernels. Neither assignment catalog lists a solution. In particular openai/math 382 handles other periods and exponential values.

**Direction (unverified).** Adapt the auxiliary-polynomial and weighted elimination machinery of Alpöge–Anonymous–Claude to cancel the prime logarithms exactly across many Sondow kernels. The main obstacle is retaining a nonzero value after the height bound. Test a second family of multipliers, joint jet constraints and local congruences, measuring the cost of each against the analytic decay.

**Obstruction (argument and computation, details in log).** For Sondow's I_m take integer weights u_m supported on 0.94N ≤ m ≤ N. Write D_s = lcm(1,...,s). If the prime logs cancel and D_{2N} sum |u_m| I_m < 1, then for all sufficiently large N the combined integral is exactly zero. In fact Q=sum u_m binom(2m,m) is either zero or has log absolute value at least (2.172714...−o(1))N, versus (log 64−2+o(1))N allowed. Group the pole indices into blocks mod l and keep two Taylor coefficients mod l². One or two prime-log cuts in common gaps yield l²|Q for each of seven intervals of l, plus first-power divisibility between N and 1.88N. Checked the identities on 27,045 clusters by exact rational computation. The estimates use the prime number theorem. This goes beyond a single kernel's nonzero log coefficients but is only a method obstruction. No Lean proof.

**Remaining gap.** Look for a reduction of the clearing factor using the same two local coefficients, or a family where the nonzero term survives the common cuts.

**Symmetric kernels (argument).** For nonzero integer P with P(1)=0, exact cancellation of *all* prime logs in the integral with numerator P(x)P(y) forces the integral above 1/62500 by a norm estimate, also for sums of squares. Conversely, if only the upper primes (n,2n] are to be absent and any polynomial of degree ≤2n is permitted, a Cauchy determinant and Minkowski give degree ≤n with integral ≤exp(−2.02n). Such examples retain smaller prime logs. The log gives the distinctions needed to interpret Ergentics §8.2.
