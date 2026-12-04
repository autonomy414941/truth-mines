# Reproducing the checks

Run these commands in this directory with Python 3. Both programs use exact
rational arithmetic from the standard library. The proof for arbitrary Borel
controllers is in [the manuscript](README.md).

```sh
python3 -B -O gate.py
python3 -B -O independent.py
```

[gate.py](gate.py) checks the critical curve at an anisotropic rational
boundary point, compares six joint Gaussian encoder costs, and verifies
the finite tail policy that strictly beats the affine optimum of 3/4.
Its controls include an encoder with the same observation law and a
different cost, a signal copied into both coordinates, and a detector
cutoff that loses the required false-alarm exponent.

[independent.py](independent.py) was written by Claude Opus 5.5 in a separate
session with the problem statement, the two reference variances, and the
proposed split. The session had no manuscript, reference code, or tools. It
derives the input covariance from stationarity. For an invertible mixing
encoder and a singular encoder it computes the quadratic decoder loss and
Gaussian conditional covariance separately. Their differences equal the
relative Fisher information integrated under the actual observation law.
Using the reference law gives the wrong answer in both cases. The split
also gives the geometric mean of the two endpoint variances in the
largest mode. Only whitespace was changed before replay. The verifier
includes 17 checks that run with Python optimization enabled.

A separate read-only Claude Opus 5.5 manuscript review checked the two
Gaussian transitions, the conditional relative entropy bound, uniqueness
at equality, optimization over all affine maps, and the strict tail
competitor. The first report requested clearer attribution of the scalar
theorem and narrower wording about the result below threshold. A fresh
read-only review accepted the revised manuscript.

## Independent rederivation

An additional blind session recovered the boundary parametrization, the
tail exponent test and the reduction of vector necessity to a largest
eigenmode. It flagged the degeneracy at zero effort weight. Indeed, at
`k = 0` every constant encoder paired with the matching constant decoder
has zero cost. The theorem assumes `k > 0`. The session did not reconstruct
sufficiency or prove boundary uniqueness. It asked whether the time split
can be chosen jointly in the anisotropic case. Equation (2) of the manuscript
holds for a single scalar split applied to the entire vector. The minimum
of its weights occurs at the largest reference variance. At equality,
equation (3) forces zero output relative entropy, and (1) then forces the
encoder itself to agree with the reference almost surely.

The session supplied [symbolic.py](symbolic.py). Its eleven groups include
two rational boundary instances, 38 smaller-mode multiplier checks, and
controls for an incorrect critical curve. The replay used SymPy 1.14.0.

```sh
python3 -B -O symbolic.py
```

The original expand-then-simplify implementation reached the replay CPU
limit. Combining the rational terms and factoring tests the same
identities exactly. The distributed script also keeps every check active
under Python optimization.

A focused blind review independently obtained equation (1), the ordering of
the admissible stationary scales, and the singular-value proof of necessity.
It reduced sufficiency to a bound on the joint posterior-mean discrepancy
and left that bound open. In the manuscript's notation its squared
discrepancy is precisely the sum of the directional Fisher informations.
Inequality (2) bounds this sum by
`(1 + r)^2 E||U - V||^2 - 2H/c_*`. This gives the requested bound and
retains the entropy term that determines equality. The read-only manuscript
audit checked this step directly. Neither blind derivation independently
established the entire theorem.
