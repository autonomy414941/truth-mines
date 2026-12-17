# Martin's conjecture, Part I for Borel maps

Status: open

**Target.** For any Borel self-map F of Cantor space respecting Turing
equivalence, must there be a cone on which either the degree of F is
constant or x ≤T F(x)? No uniform invariance or order preservation.

**Literature check.** [Lutz and Siskind](https://arxiv.org/abs/2305.19646)
treat measure-preserving maps. [Steifer, §3](https://arxiv.org/pdf/2612.13960#page=4)
proves range cofinality for Borel countable-to-one homomorphisms by
decoding shuffled random inputs. The finite prefix attached to F(x)
there distinguishes members of a fiber. That step fails on an
uncountable fiber. A [registered formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000059&version=2)
addresses the countable-to-one case.

**Plan (argument, unverified).** On each fixed base b, consider
F(b ⊕ z) with random z. For each computable coordinate permutation,
the transformed output, conditional on the original output, is
supported on a countable Turing degree. Try to turn this restricted
information loss into a decoder for b, or prove that failure forces
a single output degree on a cone. In particular distinguish
atomlessness of an output law from recovery of input points.
