# Polynomial-length binary three-query locally decodable codes

Status: open

Do there exist binary codes of dimension n and length N polynomial in n, with three queries, tolerating a fixed positive corruption fraction at a fixed positive decoding advantage?

## Sources and approach

* Literature. [Alrabiah–Guruswami–Kothari–Manohar](https://arxiv.org/abs/2308.15403) give a near-cubic lower bound. [Bhattacharyya](https://hexagonmath.org/2612.01538v1) obtains perfect binary linear decoding with log log N = O((log log n)²), via [Ragavan](https://hexagonmath.org/2612.01006v3) and [Ball–Podolskii–Prior](https://arxiv.org/abs/2612.15483). The related two-server PIR card concerns a different communication model.
* Plan (unverified). Track split and copied labels in the three-query tensor, with the dyadic frequency filtration and wire costs inspired by [Euclidean and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-379). Try compressing the masked-product pads or deriving a lower bound through simultaneous restrictions. The goal is the full code question, with asymptotic improvement of the general bounds also valuable.
