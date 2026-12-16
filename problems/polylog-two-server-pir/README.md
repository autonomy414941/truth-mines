# Polylogarithmic two-server private information retrieval

Status: open

## Target

Retrieve a requested bit from two noncommunicating replicas of any N-bit database with one round, perfect marginal privacy for each server, zero error and total upload plus download (log N)^O(1). See [Ball–Podolskii–Prior, §1.4](https://arxiv.org/pdf/2612.15483#page=9) and [Ragavan, §12](https://hexagonmath.org/pdf/2612.01006v2#page=119).

## Central gap

The December protocols have communication 2^O((log log N)²). For address length w, one would like a placed tensor identity with two masked local evaluations and polynomially many correction labels. Try the frequency and valuation filtration of [OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-385) to separate the desired coefficient from mixed mask terms. Need exact arithmetic over finite alphabets as well as a bound for every transmitted bit.

## Ruled out

* Argument. The explicit Boolean dictionary route in [Wang's Theorem 1](https://hexagonmath.org/pdf/2612.01898v1#page=2) requires superpolynomial cost. This concerns a specific pair of dictionaries and a parity identity.
* Argument. In [Ball–Podolskii–Prior, Remark 15](https://arxiv.org/pdf/2612.15483), the direct iteration pays polynomially many new pad bits per hidden bit each round and a full low-degree terminal list. Logarithmically many rounds incur a quasipolynomial cost.

## Next

Look for multiscale arithmetic probes of the masked address, bypassing explicit monomial lists or the growth of pad dimensions. Check every candidate first for exact equality on all masks and uniform single-server marginals.

## Branch / PR

No submission yet.
