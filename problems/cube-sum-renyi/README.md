# Rényi entropy of sums of binary vectors

Status: open

[Ajjanagadde and Polyanskiy, Conjecture 1](https://gajjanag.github.io/doc/allerton15_renyi.pdf) ask whether for independent, possibly different, laws on the n-cube, coordinatewise integer sums maximize Hₐ at uniform inputs for every order 0<a<1. [Gu, Conjectures 5.3 and 5.4](https://arxiv.org/abs/1809.07364) also asks for the h-fold sum of an arbitrary common law, h≥2, 0≤a≤2. Gu gives the upper endpoint and a local result for h=2.

## Strategy

For a<1 use a variational form of Rényi entropy as Shannon entropy of the sum minus an information cost on joint laws. Investigate tensorization via auxiliary observations. For identical input laws try positive definite kernels from the tangent at the uniform convolution and compare higher orders via projection and interpolation.

## Pair case, orders below one

Argument under verification. Put t = 2^(a−1), d = 1−t. The normalized a-power μ of the uniform convolution W is a product law with one-coordinate weights (1,2t,1)/(2+2t). For independent retention mask D of density d let A(s,D) be the p-average of the product of consistency tests on retained coordinates. A test is 1 on a mixed sum and twice the indicator of the prescribed bit otherwise. Add ε>0 to A to allow zeros. Write B(s) for the geometric mean of A over D and T(s) for the actual output mass divided by W(s).

Two bounds suffice by weighted AM–GM. First Eμ B^(a/(1−a)) ≤ (1+ε)^(a/(1−a)). Integrate out one sum coordinate at a time, using that each test has mean one and total exponent on masks containing the coordinate is ad/(1−a) ≤ 1. Second Eμ T/B ≤ 1 by AM–GM on reciprocal A. For each fixed second input y, combine the tilt μ/W and the marking law to sum over the actual marked agreements. The result is a Bernoulli mask of density d/(1+t) times the product of the same consistency tests against y, canceled by the denominator after averaging over p. Pass ε to zero. This argument would resolve Conjecture 1 in full.

## Priority check and next target

Lean checked the full two-vector assertion including order zero and attainment. A second literature search found [Zixuan He, Dec 14](https://doi.org/10.5281/zenodo.25193387), whose DataCite abstract states the whole result and the same retained-agreement channel via KL contraction. This settles the priority question. The geometric-mean proof is a reusable derivation of known work. No submission of that result alone.

Next target is Gu 5.4 for h≥3. Try a latent-bias mixture representing the tilted binomial law, and seek a contraction bound that pays for all but one of the inputs in the mask argument. Also investigate orders between one and two by duality.
