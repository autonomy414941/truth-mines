---
status: active
related: [p-vs-np]
summary: The rank-defect factor in the transfer from design error to uniform paths is known for every prime.
---

# Path weights in Krajíček’s pseudo-solution reduction

## Verified obstructions

Fix a restriction $\rho$ and a tree padded to depth $e$. A consistent path of effective rank $r$ has design probability $p^{-r}$ and uniform path probability $p^{-e}$. Their ratio is $p^{e-r}$. Summing over the paths counted by $\chi(P,\rho)$ and averaging over restrictions gives $\Pr[\chi=1]\ge p^{-\Delta}\Pr[\mathrm{error}]$ when the rank defect on those paths is at most $\Delta$. Krajíček gives the path weight for an arbitrary prime. Proposition 1 of the transfer note states the resulting cap explicitly. [Krajíček, §§5–6](https://arxiv.org/pdf/2609.35927#page=10) · [Transfer note, §3](https://github.com/TomzxCode/p-np/blob/7674370c0327560e8b465a954608e99823eb9013/docs/chi_transfer.md#L272-L296)

The cap cannot be discarded for arbitrary padding. Query the same row axiom at every step and give every leaf the same output pair. Every restricted design answers zero at every step. Exactly one of the $p^e$ uniform paths is consistent. The fixed pair contributes the same restriction-dependent error indicator under either measure, so the uniform event has probability $p^{-e}$ times the design error. [Transfer note, Theorem 3](https://github.com/TomzxCode/p-np/blob/7674370c0327560e8b465a954608e99823eb9013/docs/chi_transfer.md#L314-L345)

## Surviving leads

A bound on how often large defects occur for trees arising from a Frege refutation could improve the transfer. Such a bound must account for the restrictions and the leaf-error event in equation (3). A single quadratic fiber estimate under uniform inputs gives no control on either quantity by itself. [Krajíček, Theorem 6.1](https://arxiv.org/pdf/2609.35927#page=12)
