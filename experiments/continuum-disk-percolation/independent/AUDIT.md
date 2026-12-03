# Independent replay of the Gilbert disk certificate

Claude Opus 5.5 wrote the verifier and its controls from the mathematical specification and frozen parameters in a separate session without the primary C++ implementation. The specification covered the hexagonal geometry, the delayed observation rule, the rounding rules for the vacancy and scores, and the two intensities to test. The [manuscript](../README.md) proves the exploration invariant and the resulting percolation theorem.

| Intensity | States | Increasing-event tests | Failed | SHA-256 over state enclosures |
| --- | ---: | ---: | ---: | --- |
| \(9/4\) | 13,824 | 248,832 | 0 | `23698062518a01ded5bd1751ab40b8536a384f34eafc2e2f3ef1ad10bf98b304` |
| \(223/100\) | 13,824 | 248,832 | 22 | `08ea35743a29ac3f10ff2fa503650d35b8a4c7573e0c90723e746df8cf1d737d` |

Each run checked reflection in the forward axis for all 13,824 states. Both the compressed and the full threshold grid gave these digests in separate full runs. At \(9/4\) the verifier certified domination at \(p=275826624187/549755813888\) by evaluating the product law of each increasing event at that rational number. This exceeds the \(1001/2000\) used in the main proof.

The independent geometry labels each triangle by its integer lattice anchor and its orientation. Nine vertex-pair squared distances determine every permitted bridge. The code forms an exponent histogram for each joint void moment and encloses the rational powers in units of \(2^{-123}\). NumPy's weighted histogram sums nonnegative integers with total at most \(96^3\), so every weight and every addition is exact in binary64. Each 31-bit integer limb dotted with that histogram gives less than \(2^{31}96^3<2^{51}\) before assembly with arbitrary-precision integers. The test signs and the comparison with the product law use integers and fractions.

The control suite passed all 22 checks. A second calculation of the maximum-score law by finite differences checked 2,808 event probabilities on four small meshes. Two additional tests enumerated all 64 occupancy patterns on the six-triangle cell. The suite detected six planted faults covering the thinning bins, cell translation, turning angle, unconstrained coordinate, entrance conditioning, and reflection. A sampled point-level diagnostic is also included in the controls. The certificate itself uses only the deterministic calculation.

Run the two certificate commands and the control suite listed in the [manuscript](../README.md). The default precision is four 31-bit limbs. The optional flag `--no-compress` expands the threshold grid and reproduces the same enclosure digest.

The primary C++ replay used GCC 13.3.0. The independent replay used Python 3.12.3 and NumPy 1.26.4. Source digests for the commands in the manuscript follow.

| File | SHA-256 |
| --- | --- |
| `verify.cpp` | `84fba6235a9ebc69709ea50fbe03712fc0592cd85e5ba19c5003af68a5f78e75` |
| `small_controls.py` | `12035e8ee650609fb4127c122c122627cffa935d70ba071e9fe6d64f40f83908` |
| `independent/verify.py` | `f9ac03e9d0a4289705420af895ed7c36c1a00cb622c3fe6309d562af4c1dd05a` |
| `independent/controls.py` | `acbdee460cc8a2ce4a83de4bafe41c375103655237653d2cf806b97c8268fd64` |

A separate Claude Opus 5.5 session reviewed the theorem, the manuscript, the packaged sources and their recorded digests. Its final verdict accepted the theorem and the manuscript. That session inspected the replay evidence. The full executions reported above were run separately.
