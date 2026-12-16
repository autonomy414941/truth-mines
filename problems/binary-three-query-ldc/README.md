# Polynomial-length binary three-query locally decodable codes

Status: parked

Do there exist binary codes of dimension n and length N polynomial in n, with three queries, tolerating a fixed positive corruption fraction at a fixed positive decoding advantage?

## Sources and approach

* Literature. [Alrabiah–Guruswami–Kothari–Manohar](https://arxiv.org/abs/2308.15403) give a near-cubic lower bound. [Bhattacharyya](https://hexagonmath.org/2612.01538v1) obtains perfect binary linear decoding with log log N = O((log log n)²), via [Ragavan](https://hexagonmath.org/2612.01006v3) and [Ball–Podolskii–Prior](https://arxiv.org/abs/2612.15483). The related two-server PIR card concerns a different communication model.
* Plan (unverified). Track split and copied labels in the three-query tensor, with the dyadic frequency filtration and wire costs inspired by [Euclidean and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-379). Try compressing the masked-product pads or deriving a lower bound through simultaneous restrictions. The goal is the full code question, with asymptotic improvement of the general bounds also valuable.

## Progress and handoff

* Argument. Compressing both seed and correction in the existing three-block tabulation to O(log n) contradicts Ragavan Theorem 11.9 via a two-server linear PIR of cost 2L+b+1. The log gives the reduction. A different three-query structure is needed for polynomial length.
* Argument. For XOR decoders using binary group translations, the log derives an exact dimension test in a square-zero algebra with one formal frequency variable. It reduces two copies of a d-dimensional shift space to one, keeping track of the multiplicity via powers of the variable. All dependencies on degree-two labels lift through degree four.
* Computation. For single-weight layers adjoined to the basis and zero through dimension eight there was no gain beyond quadratic. This is a test of a special architecture only.
* Next. Look for an obstruction to lifting dependencies starting in degree five, or a mechanism using noncommuting query permutations. The general upper and lower bounds remain separated. No submission.
