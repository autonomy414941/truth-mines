# Lower bounds for the contact process and oriented percolation

For the nearest-neighbor contact process on the integer line with recovery rate one and infection rate λ per occupied neighbor, and for independent oriented bond and site percolation on the square lattice with two forward neighbors, the following strict lower bounds hold.

| Critical parameter | Lower bound | Rooted window | States checked |
| --- | ---: | ---: | ---: |
| Contact λ_c | 159/100 = 1.59 | 33 | 4,294,967,296 |
| Oriented bond p_c | 5247/8192 = 0.6405029296875 | 32 | 2,147,483,648 |
| Oriented site p_c | 1751/2500 = 0.7004 | 31 | 15,346,786 |

In each model a finite window with an occupied tail dominates the growing cluster. A bounded correction to the right edge gives strictly negative drift in every state. The contact witness uses a factored potential and an additional function of the first fourteen bits. The bond witness uses two integer upper transfers to refine a factored potential. For site percolation, identifying rows with the same available children reduces a billion rooted words to fifteen million exact classes.

[Domination and extinction proof](right-edge.md) · [Finite inequalities and certificate construction](finite-computation.md) · [Prior bounds and sources](sources.md) · [Independent verification and controls](audits.md)

## Replay

Run from this directory with Python 3, NumPy and a C++ compiler supporting OpenMP, 128-bit integers and C++20. A full bond check uses about 26 GiB of RAM and an 8 GiB temporary file. Run the three checks separately on a memory-constrained machine. The final decisions use signed integer operations.

```sh
g++ -O3 -std=c++20 -march=native -fopenmp -shared -fPIC dotmax.cpp -o dotmax.so
python3 contact_verify.py certificates/contact.npz

g++ -O3 -std=c++20 -march=native -fopenmp bond_verify.cpp -o bond_verify
python3 certificate.py bond certificates/bond.npz bond.i32
./bond_verify 32 bond.i32 3

g++ -O3 -std=c++20 -fopenmp -shared -fPIC site_transfer.cpp -o site_transfer.so
python3 certificate.py site certificates/site.npz site.txt
python3 site_verify.py 31 1751 2500 site.txt
python3 independent/site/verify_site_drift.py --L 31 --p 1751/2500 --cert site.txt
```

The maximum contact numerator is −66,133,412,266 over 50,000,000,000,000. The bond upper transfer gives successive maxima of 3926, 594 and −112 over 1,000,000. The primary site upper bound is −61,266 over 1,000,000,000. The independent site verifier, using additional fractional bits, gives −501,987,096 over 8,192,000,000,000. A strict negative maximum suffices at each tested parameter.

## Small-window reproductions and controls

The bundled small certificates use integer units of one billionth. The final bond control checks positive drift in **every** state of the width-ten approximation at 0.63329. Stationarity rules out any negative one-step Poisson certificate for that finite chain at this parameter. The control concerns the approximation's speed. It gives no survival bound for percolation.

```sh
python3 independent/prefix.py selftest
gzip -dc controls/contact-fixed.txt.gz > contact-small.txt
python3 independent/prefix.py contact --L 18 --param 7759/5000 --pot contact-small.txt
gzip -dc controls/bond-fixed.txt.gz > bond-small.txt
python3 independent/prefix.py bond --L 10 --param 1979/3125 --pot bond-small.txt
gzip -dc controls/bond-negative.txt.gz > bond-control.txt
python3 independent/prefix.py bond --L 10 --param 63329/100000 --pot bond-control.txt --control
python3 independent/site/selftest.py
```

The contact and bond calibrations give strict negative drift at 1.5518 and 0.63328 respectively. The generic prefix-tree verifier also checks truncations stopping at a prescribed number of occupied sites. At λ=1.59, the fitted corrected drift was about +0.06566 at fixed length 18 (131,072 states). Stopping at the seventh occupied site or length 21 increased it to about +0.13127 (60,460 states). Even a cap of nine at length 22 gave about +0.08953 with 401,930 states. These comparisons motivated retaining more tail information. The large certificates above use the factored and availability constructions.

At contact state 163840 the same factors without the head correction have positive drift numerator 11,547,329,159. Restoring f gives −512,414,147,383 with the same denominator, 50,000,000,000,000. The bond factorization before refinement also fails the uniform sign test, as its first maximum shows.

```sh
python3 controls/contact_head.py
```
