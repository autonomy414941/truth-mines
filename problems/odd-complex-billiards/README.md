# Odd reflective complex planar billiards

Status: closed

[Glutsyuk, §6, Conjecture A](https://arxiv.org/abs/1405.5990). Can an odd number of complex analytic planar mirrors admit an open family of periodic polygons with the complex reflection law? Focus on arbitrary odd periods, including mirrors through the isotropic points at infinity.

* Literature. [Glutsyuk 2013](https://arxiv.org/abs/1309.1849) proved the algebraic case when all mirrors avoid both isotropic points at infinity. [Jandhyala 2026](https://hexagonmath.org/2612.01865v1) claims period five for complex analytic mirrors. [Peng and Wu 2026](https://hexagonmath.org/2612.02351v1) claim the real smooth Ivrii conjecture using positive action. Complex reflectivity, allowing zero signed action and mirrors with no real structure, is a different question.
* Approach, argument to test. Price the two null coordinates of the reflected direction separately as in [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-382). On lines y=qx+h use the symplectic area density dq∧dh/q^(3/2). At an isotropic specialization q→0 with h generic, it should prevent cancellation of the leading term of the line offset normalized by √q relative to any fixed center. Try to propagate parity of turning across isotropic branches of the mirrors, beginning with arbitrary complex circles and lines.

## Superseded, 17 Dec 2026

* Literature check. The prior-art query surfaced a separate [Peng–Wu preprint of 15 Dec 2026](https://doi.org/10.5281/zenodo.25226453). I checked its [DataCite abstract](https://api.datacite.org/dois/10.5281/zenodo.25226453), which explicitly claims all of Conjecture A for complex analytic and even formal germs, with no restriction at isotropic infinity, as well as Conjecture B and a classification for even periods. This is the exact target in greater generality than the proposed route. Close as duplicate of an external result. I have not independently verified their proof.
* Argument, incomplete. For circles in null coordinates (X−a)(Y−b)=R, reflecting y=qx+h sends the slope to q' with qq'=((Y−b)/(X−a))². If v(q)=s and v(h−b+qa)<s/2, the two terms in (Y−b)−q(X−a) have different orders. An initially odd integral s then remains odd with s'≡−s mod 4, excluding odd closure. The expected strict inequality follows formally by comparing the order of dq∧dh/q^(3/2) in one isotropic specialization. The full argument would require controlling the valuation and differentials at every step. No Lean claim or submission.
