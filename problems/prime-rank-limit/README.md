# Analytic rank of reductions at primes

Status: open

[Kopparty, Moshkovitz and Zuiddam, Theorem 4 and following question](https://drops.dagstuhl.de/storage/00lipics/lipics-vol169-ccc2020/LIPIcs.CCC.2020.35/LIPIcs.CCC.2020.35.pdf#page=7) identify the liminf of analytic ranks modulo primes of an integral trilinear tensor with its geometric rank. Can one replace the liminf by a limit?

Argument to check. Use Gaussian integer pairs as inputs and output, with bilinear map ((a,b),(c,d)) ↦ (a conjugate(c), ad+bc). This gives a 4 by 4 by 4 tensor over the integers. At inert primes the common zeros have either input zero or a=c=0, hence dimension four. At split primes set the same split coordinate of both a and c to zero, leaving only one condition on the other coordinates, hence dimension at least five. Aim to compute both point counts exactly, certify the two subsequential limits and disprove convergence. Related idea from [PR 678](https://github.com/tomato414941/truth-mines/pull/678) over extensions of a fixed finite field. Here the coefficients and tensor order must stay fixed as primes vary.
