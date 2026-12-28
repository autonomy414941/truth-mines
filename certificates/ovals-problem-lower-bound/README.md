# Ovals Problem Lower Bound (Pointwise Weight Constant)

Exact rational dual and primal certificate for the relaxed length-profile infimum $W = \inf_L W(L) \in [0.9622182822, 0.9622184991]$ improving over the Hölder constant in the ovals problem lower bound.

## Mathematical formulation

A **length profile** on $(0, \pi)$ is a function $L(t) = \mu_1((0, t]) + \mu_2((t, \pi])$, where $\mu_1$ and $\mu_2$ are positive measures on $(0, \pi]$ with combined total mass $\mu_1((0, \pi]) + \mu_2((0, \pi]) = 2\pi$ satisfying the closure condition $\int_{(0, \pi]} \cos t\, d(\mu_1 - \mu_2)(t) = 0$ (so every admissible profile is right-continuous on $(0, \pi)$). The normalized energy functional is
$$W(L) = 2\pi \int_0^\pi \frac{\sin^2 t}{L(t)^2}\, dt,$$
and $W = \inf_L W(L)$ denotes the infimum over **all** admissible length profiles $L$ (neither symmetry nor monotonicity is assumed in the admissible class):

- **Dual lower bound (`dual_lower_bound`)**: Using the fixed certificate cutoffs $t_1 = \mathrm{BASE\_ANGLE} = 619/5000$ and $t_2 = \mathrm{CAP\_ANGLE} = 282969/200000$ (`certify_pointwise_weight.py:27-28`), the piecewise dual multiplier produces rational enclosures $K(t_1, t_2)$ and $m(t_1, t_2)$ certifying $W(L) \ge 4 K(t_1, t_2)^3 / (\pi \max(1, m(t_1, t_2))^2) \ge 0.9622182822$ universally for every admissible length profile $L$.
- **Primal upper bound (`primal_upper_bound`)**: At those same cutoffs $t_1 = 619/5000$ and $t_2 = 282969/200000$, setting $r = \sin(t_1)^{1/3}$ (with $\sin(t_2) \le 8 \sin(t_1)$ checked), the single explicit right-continuous witness profile defined on $(0, \pi)$ by $L(t) = C r$ on $(0, t_1] \cup [\pi - t_1, \pi)$, $C \sin(t)^{1/3}$ on $(t_1, t_2) \cup [\pi - t_2, \pi - t_1)$, and $2 C r$ on $[t_2, \pi - t_2)$ — equivalently, symmetric almost everywhere ($L(\pi - t) = L(t)$ for $t \notin \{t_2, \pi - t_2\}$, with $L(\pi - t_2)$ set to its right limit $C \sin(t_2)^{1/3}$ as in `certify_pointwise_weight.py:253-255`) — where $C$ is fixed by the closure identity $\pi / C = r(1 - \cos t_1) + \int_{t_1}^{t_2} \sin(t)^{4/3}\, dt + 2 r \cos t_2$ (`certify_pointwise_weight.py:265`) and the admissibility guard $C r \le 2\pi / 3$ (implying $C r \le \pi$) is verified afterwards (`lines 266-267`), certifies $W \le W(L) \le 0.9622184991$.

## Files

- `certify_pointwise_weight.py` — self-contained exact-rational (`fractions.Fraction`) verifier computing the certified dual lower bound, primal length-profile upper bound, and gain over the Hölder constant.
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/ovals-problem-lower-bound --tier all
```
