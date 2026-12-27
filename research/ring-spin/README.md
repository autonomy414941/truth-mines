# Tests of a parallel spinor equality at a five-dimensional end

These are reproducible exact computations on the usual stationary time
sections. They test a proposed mechanism for smooth rigidity. Both the
spherical and ring metrics admit axial symmetries.

Write h for the four-dimensional spatial metric, β for the time-space
covector and f for minus the norm squared of the stationary Killing
field in signature −++++. For a regular finite-order spin connection
with zero flat part, a necessary condition for a parallel line is
proportionality between the projected leading angular coefficients
of h and those of β ⊗ β/(1−f). The two columns in each output row are
the corresponding coefficients on a complex null direction. The two
signs test the two chiralities. No angular averaging enters this test.

Use Python 3 with SymPy and python-flint. Tested with SymPy 1.12 and
python-flint 0.9.0. Run each file below in this directory.

| Script | Check |
|---|---|
| `spin_moment_mp.py` | Two-spin Myers–Perry, both leading minors vanish. |
| `spin_moment.py` | Balanced Emparan–Reall, both leading minors equal 165888/15625. |
| `spin_moment_ps.py` | Two-spin Pomeransky–Senkov, both leading minors are nonzero. |
| `spin_diagonal_check.py` | Independent calculation from the diagonal radial equation. |
| `raw_end.py` | Cleared physical components, both radial contractions and the diagonal reduction, including an extremal sample. |
| `symmetric_chart.py` | Axis identity for all parameters and the four radial cancellations in a symmetric chart. |
| `null_frame.py` | Clifford projection and the two boosts for all four sign choices. |
| `twistor_projection.py` | The projective divergence identity in a moving frame. |

For the parametric check, first run
`python3 spin_family_four.py >spin_family_four.txt`, then
`python3 spin_elim_four.py`. The resultant gcd is
(t³(t−1)¹²(t+1)²), nonzero in the balanced range 0 < t < 1.
The first script factors a large family of exact polynomial minors.
The second expects its own generated text file and the indicated
algebraic print format.

The source metric for the two-spin ring is
[Pomeransky–Senkov, (1)–(5)](https://arxiv.org/abs/hep-th/0612005).
The constant normalization is fixed separately for each metric.
Passing the finite test is only a necessary condition.
