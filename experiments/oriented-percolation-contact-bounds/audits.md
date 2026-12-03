# Independent verification

Separate Claude Opus 5.5 sessions received the model conventions, the certificate formats and the inequalities to check. They implemented the three verifiers without reading the production source. A separate Opus 5.5 manuscript review examined the infinite-volume argument, the primary recurrences, coverage, integer ranges and rounding. It accepted the proof and implementation for all three parameters. The computations below were run separately from that manuscript review.

| Model | Exhaustive independent check | Largest certified drift |
| --- | ---: | ---: |
| Contact | 4,294,967,296 rooted words | −66,133,412,266 / 50,000,000,000,000 |
| Oriented bond | 2,147,483,648 rooted words | ≤ −119 / 1,000,000 |
| Oriented site | 15,346,786 availability masks | ≤ −501,987,096 / 8,192,000,000,000 |

The contact verifier tracks visited states in a bitmap, groups them by retreat distance and evaluates products of integer limbs in binary64 with exactness bounds. Signed 128-bit integers combine the limb results. It also evaluates 2,108 rows by directly listing contact-process events, and checks the maximizing state 2,148,073,472 separately. The primary verifier uses signed integer products throughout and obtains the same maximum. A second exhaustive independent run with f set to zero gives a positive maximum numerator of 872,354,419,521 and rejects the altered certificate.

The bond verifier expands both factors itself and cross-checks 4,106 selected entries with Python integer dot products. It keeps six additional fractional bits in the conditional expectations. Its successive maximum differences, in units of one millionth, are 3921, 587 and −119. Rounding intermediate expectations more finely changes the integer witness after the first pass. Each verifier proves its own corrected witness satisfies the inequality. Starting from a zero potential, the independent verifier rejects the same three-pass test with maximum differences 174294, 130236 and 107422. At p = 5300/8192 the independent verifier also rejects the original factors after three passes, with a maximum upper difference of 156793 over 1,000,000. The bond checks also pass 224 small exact-rational cases and detect all five tested code mutations.

The site verifier constructs the allowed masks both from parent words and by the forbidden-substring criterion. The worst certified row is mask 2,003,230,175. Subtracting one full potential unit at that mask makes the same full verifier reject the changed certificate, with maximum upper numerator +8,191,471,339,526 over 8,192,000,000,000. The small-window battery passes 222 checks and detects all 14 tested code mutations.

## Reproduce independently

The commands start in the experiment directory. Expand the site potential as in the [main replay instructions](README.md). All three independent checks require Python and NumPy. The contact and bond checks also require a C++ compiler with OpenMP. Run the full checks separately if memory is limited.

```sh
python3 independent/contact/verify.py certificates/contact.npz --threads 8
python3 independent/contact/selftest.py

g++ -O3 -std=c++20 -march=native -fopenmp independent/bond/bond_edge_verify.cpp -o bond_independent
python3 independent/bond/npz_to_raw.py certificates/bond.npz bond-factors
./bond_independent --u bond-factors/U.i32 --v bond-factors/V.i32 --hsample bond-factors/hsample.txt --steps 3 --threads 8
python3 independent/bond/selftest.py

python3 independent/site/verify_site_drift.py --L 31 --p 1751/2500 --cert site.txt
python3 independent/site/selftest.py
python3 independent/site/mutate_cert.py --L 31 --cert site.txt --kind bump-mask --mask 2003230175 --out site-corrupt.txt
python3 independent/site/verify_site_drift.py --L 31 --p 1751/2500 --cert site-corrupt.txt
```

The last command reports failure on the changed certificate and exits with status 1.

## Certificate fingerprints

| Compressed input | SHA-256 |
| --- | --- |
| contact.npz | `dfa2894c8408a356701393a917b66ccdf75002d9d5952a62a49a363bbe92ee39` |
| bond.npz | `d5c55ab1f12c500d741e70ded2fc4194f9a4dcab86a087b0b632672f4c3adb18` |
| site.npz | `c04e83f06b6922effd2060a7eafcbffb2167c9f09a5f7e81e384e9eb1b7dd479` |
