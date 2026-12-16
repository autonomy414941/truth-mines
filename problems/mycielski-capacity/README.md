# Strict Mycielski increase for Shannon OR-capacity

Status: open

## Target

Resolve the nonattainment case of [Lavi and Sason, Section 8,
Question 2](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf#page=40).
Does C(M(G))>C(G) for every finite simple distinguishability graph?
[Csonka and Simonyi, Theorem 1](https://arxiv.org/abs/2312.09224)
prove this for C attained at a finite length. The fractional Haemers
formula is separate.

## Approach

**Argument to explore.** Seek a block length n and an assignment
of one coordinate i to every word over V(G), such that tuples getting
the same coordinate i never have their only distinguishable pair at i.
Then lifting exactly that letter to the clone layer gives a homomorphism
of the OR power of G into the OR power of M(G) with the all-apex word
adjacent to the whole image. This would give C(M(G))^n ≥ C(G)^n+1
without an attainment assumption, and the same inequality for every
spectral point. For complete graphs the modular checksum assignment
in the cited paper works. General G has nonidentical confusable pairs
outside the chosen position, so a modular checksum need not work.
