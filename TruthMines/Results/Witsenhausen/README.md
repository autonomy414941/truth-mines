# Sharp two-term asymptotics for Witsenhausen's original scaling

Let $X$ be a centered Gaussian random variable of standard deviation $\sigma$ and let $Z$ be an independent standard Gaussian. Write $V(a,\sigma)$ for the infimum over Borel measurable policies $f,g : \mathbb{R} \to \mathbb{R}$ of

$$
\mathbb{E}\bigl[a(f(X) - X)^2 + (f(X) - g(f(X) + Z))^2\bigr].
$$

For $a = k^2$, $k\sigma \ge 1$, and $L = \log(1/k) \ge 1$, this package proves

$$
\left|\frac{V(k^2,\sigma)}{k^2} - \frac{4L + \log(2L)}{3}\right| \le 17,
$$

covering Witsenhausen's original $k\sigma = 1$ regime with no regularity assumptions on an optimizer. A more general finite-width bound holds for every $\sigma > 0$.

## Formal layout

- [Statement.lean](Statement.lean) declares `risk`, `loss`, `cost`, `value`, `spacing`, `Claim.value_bounds`, and `Claim.optimal_cost_asymptotic`.
- [Solution.lean](Solution.lean) proves `value_bounds` and `optimal_cost_asymptotic` using the supporting modules [Problem.lean](Problem.lean), [Scale.lean](Scale.lean), [Overlap.lean](Overlap.lean), [Grid.lean](Grid.lean), [Deficit.lean](Deficit.lean), [Window.lean](Window.lean), [Lower.lean](Lower.lean), [Lattice.lean](Lattice.lean), [Tail.lean](Tail.lean), and [Upper.lean](Upper.lean).
