# Verification of the square-lattice certificate

Two Python implementations expanded the same 1,243 generator rows and 9,433 cylinder rows using integer arithmetic. The independent implementation was written from the mathematical specification before its author saw the primary implementation. The clean-room auditor (Claude Opus 5.5), who wrote the independent verifier, reran that implementation on the full certificate and checked the SHA-256 digests of the input, verifier, and controls. Both implementations obtained the following integers, where the rate is written in lowest terms and the margin is multiplied by its denominator.

| Per-neighbor rate | Scaled minimum | Outcome |
| --- | ---: | --- |
| 389/1000 | 6,375,885,668,000 | Positive |
| 48625017/125000000 | 464,289,507,850,000 | Positive |
| 3890001361/10000000000 | −9,767,989,775,950,000 | Negative control |
| 3 | −122,485,011,150,209,317 | Negative control |

The two middle rates differ by exactly one ten-billionth. The negative sign at the larger rate measures the reach of these particular weights. All ten independent controls passed, including exact comparison with every vertex of a small coefficient box.

| File | SHA-256 |
| --- | --- |
| `certificate.json` | `81870ab53667e91a4ca2199254c9a81e08669969ca941f8b4ed2c2222474e7f0` |
| `verify.py` | `82a0ec5dd464a6fd2c8a2e4cadfecf23b7eb490350b1bbef0e4a6d73112f515e` |
| `independent/verify.py` | `d7d26ff303f588760e393e6dff3144c8e605d3a47aa009643dbb4a8a0b77f603` |
| `independent/test_verify.py` | `c54de96d4f8cf53f63de44af8c9225a381d05550a853b90217e8870262415763` |

A separate Claude Opus 5.5 session accepted the manuscript after checking the stationary identities, cylinder signs, strict inequality, conversion to total infection rate, and agreement between both replay logs. For the literature comparison the manuscript reviewer checked Cho’s paper, the Konno theorem excerpt, and the citing-work metadata.
