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
