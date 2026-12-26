# Quantitative Cramér–Wold with optimal dependence on the moment order

The Results entry points in `TruthMines.Results.CramerWold` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Let μ and ν be arbitrary Borel probabilities on Euclidean space of dimension
d ≥ 1. Write W for their first Wasserstein distance. For a uniform unit vector
θ let L(θ) be the first Wasserstein distance between the laws of the scalar
projections onto θ. Use the three discrepancies

```
P = sup_θ L(θ)
R = (E_θ L(θ)²)^(1/2)
D = sup_{r>0} (E_θ |φμ(rθ) − φν(rθ)|²)^(1/2) / r
```

where φ is the characteristic function with phase exp(i⟨x,ξ⟩).
Set α = 2/(d+2) and q′ = q/(q−1) for any real q > 1.

## Results

[Upper.lean](Upper.lean) proves D ≤ R ≤ P and both of the following
inequalities. The same numerical constant works for every d and q.

* `finite_moment` assumes both integrals of ‖x‖^q are at most B^q,
  with B > 0. It proves **W ≤ 83016 B^(1−α) (q′ D)^α**.
* `weak_moment` assumes only that both probabilities of ‖x‖ ≥ t are at
  most (B/t)^q for all t > 0. It proves **W ≤ 83016 q′ B^(1−α) D^α**.

The direct max-sliced corollaries are `max_sliced` and `max_sliced_weak`.
[Examples.lean](Examples.lean) gives matching lower bounds for the dependence
on q in every dimension d ≥ 2. At B = 1, for each q > 1 there are

* probabilities in the ordinary class with W ≥ 1/16 and P ≤ 2/q′
  (`Sharp.sharp_moment`),
* probabilities in the weak class with W ≥ q′/8 and P ≤ 4
  (`Sharp.sharp_weak`).

Consequently even with the largest of the three discrepancies, an estimate
W ≤ K P^α on the ordinary unit class requires K ≥ (q′)^α/32. The weak
class requires K ≥ q′/32. Thus the dependence on q and d at this exponent
is sharp up to absolute factors. No optimal numerical constant is claimed.

The Lean definitions use dual Lipschitz tests vanishing at zero and the
absolute difference of their integrals. See `transport` in
[SpectralBound.lean](SpectralBound.lean) and `line`, `rms` and `peak`
in [Lines.lean](Lines.lean). Identification with the infimum over
couplings uses the usual Kantorovich–Rubinstein theorem externally.
[Frequency.lean](Frequency.lean) and [Comparison.lean](Comparison.lean)
use all ξ as representatives of the frequency spheres, with r = 2π‖ξ‖
and a zero contribution at ξ = 0. Uniform directions come from the
normalized Haar law on the orthogonal group. The comparisons involve
only measures with a finite first moment.

## Relation to previous results

[Bobkov and Götze, Theorem 1.1](https://arxiv.org/abs/2412.10276) prove
the max-sliced inequality for ordinary moments with exponent
2/(2+dq′). At the start of §2 they ask whether this exponent is optimal,
even allowing the constant to depend on q and d. For every finite q > 1 the
exponent can be increased to 2/(d+2). In d ≥ 2 this is the largest possible
exponent by the compact examples of
[Niles-Weed and Shkrob, Theorem 1.1](https://arxiv.org/abs/2608.13374).
Their result on the unit ball applies since the ball lies in each unit
moment class. This last obstruction to increasing the exponent is an
external theorem. The lower bounds for the moment-order dependence above
are proved here in Lean. In d = 1 the projection already gives W.

[Zighem, Remark 3.6 and §5](https://arxiv.org/abs/2612.02888) gives
the exponent for R on a fixed ball and discusses extension to unbounded
supports. The [mean-sliced comparison](../MomentSlicing/README.md)
in this repository uses the first angular moment of L and gives the
exponent 1/d for lines. These are different data. For d > 2 the exponent
here is larger, and the proof uses the angular second moment only one
frequency radius at a time.

## Proof of the upper bound

1. **Frequency comparison.** [Oscillation.lean](Oscillation.lean) tests
   each projection with a norming real functional applied to a complex
   exponential, subtracting its value at zero. This proves D ≤ R without
   losing a factor for the real and imaginary parts.
2. **Local estimate.** Start with a compact Lipschitz probe f at spatial
   radius ρ. Smooth twice with a probability bump K of radius u²ρ when
   u² ≤ 1/2. [Angular.lean](Angular.lean) chooses a rotation so the
   squared Fourier defect weighted by |K̂|² costs at most D² times the
   squared L² norm of K. Pair one smoothed factor with that kernel in
   [Pairing.lean](Pairing.lean). Plancherel on the directional derivatives
   of the other factor gives a volume bound by [Energy.lean](Energy.lean).
   The unit ball volume cancels against the normalization of K in
   [Kernel.lean](Kernel.lean). This gives a Fourier term 8(12/u)^d D.
   The smoothing error is at most 32u²ρ and vanishes on the interior
   where both convolutions see zero. For large u the zero approximant
   suffices. See `Patch.price` in [Patch.lean](Patch.lean).
3. **Summation.** Use a central cutoff of radius B and differences of
   cutoffs at ρᵢ = B·2^i and 2ρᵢ. On the ith difference use uᵢ =
   u·2^((q−1)i/4). The error is charged only on ‖x‖ ≥ ρᵢ. The geometric
   sum of the Fourier costs is at most an absolute multiple of
   q′(12/u)^d D. The weak tail bound gives a total approximation error
   O(q′Bu²). With an actual moment use the pointwise inequality
   ∑_{ρᵢ≤‖x‖} ρᵢ^q ≤ 2‖x‖^q before integration, giving O(Bu²).
   [Shells.lean](Shells.lean), [Weights.lean](Weights.lean) and
   [Moments.lean](Moments.lean) handle these estimates and convergence.
4. **Optimization.** [Balance.lean](Balance.lean) balances the two
   powers of u, including the case D = 0. The base 12 of the dimensional
   factor enters the final bound only through its square.

## Why the constants have to grow

Take a Pareto random variable X of shape s = 2q−1 and scale one. Choose
a vector V independently with probabilities 1/4, 1/4 and 1/2 on e₁, e₂
and −(e₁+e₂)/2 respectively. Compare the law of tXV with its reflection.
The vector V has mean zero and norm at most one.

* For any scalar probe f and 0 ≤ a ≤ 1, the part of E f(aX) on X ≥ 1/a
  equals a^s E f(X) when a > 0. The omitted part has magnitude at most
  (a−a^s) E X. The same quantity bounds the error from replacing a^s
  by a. Bernoulli's inequality yields (a−a^s)s/(s−1) ≤ 1. See
  [Pareto.lean](Pareto.lean) and [Scaling.lean](Scaling.lean).
* Apply the estimate to the odd difference f(z)−f(−z) at scale t.
  For every signed coefficient |a| ≤ 1 the response is linear in a
  up to error 4t. These linear terms cancel for every projection since
  E V = 0. See [Cancellation.lean](Cancellation.lean) and
  [Fan.lean](Fan.lean).
* The probe max(0, min(x₁,x₂)) detects the reflected diagonal ray.
  The gap is t E X / 4 ≥ t q′ / 8. The weak tail scale is t and the
  q moments are at most 2 q′ t^q. Use t = 1 for the weak class and
  t = 1/(2q′) for the ordinary class. See [Ray.lean](Ray.lean),
  [Quadrant.lean](Quadrant.lean) and [Examples.lean](Examples.lean).
