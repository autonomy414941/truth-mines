# Verification record

## Manuscript

A single adversarial Gemini referee read the manuscript and returned **ACCEPT**. The review checked the boundary orientations, the nonvanishing lens-space pairing, the effect of rescaling a generator on both weights and monodromies, the order-thirteen signature specialization, and the scope of the order-seven counterexample. The closed fixed-point congruence is attributed to prior work. The claims about changing markings use the branches of the specified cap.

The referee requested two expository clarifications. Theorem 1 specifies a symplectic action. The homology argument for order thirteen spells out where condition (iii) is used and the Euler characteristic lost when an exceptional chain is contracted. The final text also derives the surjection from the boundary of the smooth cap directly from its ball attachments.

## Exact replay

Run `python3 -E -B -O verify.py`. The verifier checks the twelve printed triples and each common unit rescaling, then enumerates the 36, 100 and 144 normalized local identifications at orders 7, 11 and 13 respectively. It tests the order-thirteen obstruction by clearing denominators in the cyclotomic field and by specialization at a primitive thirteenth root in the field of 53 elements.

For controls it checks that the printed order-seven marking passes monodromy, that all twelve printed triples pass the signature test alone, and that projective-linear weight triples at each of the six primes pass both fixed-point tests. In particular, it accepts the surviving order-seven triple and rejects the surviving order-thirteen triple under the signature test. The topological implications are paper proofs.
