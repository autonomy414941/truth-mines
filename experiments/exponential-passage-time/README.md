# Bounds on the axial time constant of exponential first-passage percolation

Let μ be the limiting passage time per horizontal lattice step from the origin to (n,0) in the square lattice, with independent mean-one exponential times on undirected nearest-neighbour edges. Then

$$
\frac{4}{11}\log\!\left(\frac{63}{25}\right) < \mu \le \frac{452086}{1000000}.
$$

The lower endpoint is 0.3360941460…; the upper endpoint is exactly 0.452086. The width is less than 0.116, compared with 0.203143 for the earlier interval [0.300282, 0.503425]. The latter values appear in Tables 1 and 3 of Alm and Parviainen (2002). [Journal article](https://doi.org/10.1017/S0963548302005266) · [Author's full text, Paper II](https://www2.math.uu.se/~robert/completelic.pdf)

The upper certificate follows the infection through successive columns. Keeping three partially infected columns preserves paths that can help after the next advance. The lower certificate counts first exits from overlapping rectangles. The expected sum of their discounted exit weights is below one, even after filling some rear columns for free. Both comparisons use the same Poisson representation of undirected exponential growth. The proof includes the passage from the finite recurrences to the infinite-lattice constant. [Proof](proof.md)

## Replay the certificates

For an automatic check of both endpoints, run `OMP_NUM_THREADS=8 python3 -B verify.py` (independent, under 4 GiB), or add `--primary` (about 18 GiB peak). The driver builds in a temporary directory and checks all ten pairs of residuals and the final exit mass.

The programs reconstruct the potentials from the listed parameters. A C++20 compiler with 128-bit integers and OpenMP suffices. The small reference checks require Python 3 with its standard library. Run these commands in this directory.

```sh
g++ -O3 -march=native -std=c++20 -fopenmp upper.cpp -o upper
g++ -O3 -march=native -std=c++20 -fopenmp lower.cpp -o lower
OMP_NUM_THREADS=8 ./upper 13 3 3 2 10
OMP_NUM_THREADS=8 ./lower 1 13 7 4 11 4 63 25 10000000
python3 -B small_boxes.py
```

| Certificate | Parameters | Final integer check |
| --- | --- | --- |
| Moving window | Width 13, front/middle/rear run caps 3/3/2, ten sweeps | Maximum residual 452086 at scale 1000000 |
| Discounted colony | Columns −1 through 13, seven rows, trailing depth four, θ=11/4, s=63/25 | Exit mass at the seed ≤ 9891384/10000000 < 1 |

Each upper sweep covers 4,629,252,852 transient triples and 2,249,394 epoch states. The primary program stores 17.25 GiB of four-byte entries in the transient table. The lower sweep checks 3,198,156,672 states across the fourteen possible tip columns. Consecutive slabs use up to 4 GiB. The two verifiers run separately.

## Small reproduction

For a quick check of improvements on both sides, set the window arguments to `7 2 2 1 10`. Both programs give μ≤0.478353 from 66,816 transient triples per sweep. The explicit three-by-three rectangle in `small_boxes.py` gives μ>log(167/50)/4>0.3014. These smaller certificates have separate parameters and do not require the full production runs.

## Independent replay

The independent upper verifier stores adjacent layers of equal total population; the lower verifier uses column-specific units and retains only the part of a completed layer needed at the next layer. These implementations were written from separate model specifications. The upper replay uses less than 4 GiB for its tables at the stated parameters.

```sh
make -C independent/window
OMP_NUM_THREADS=8 independent/window/markov_cert 13 3 3 2 10
OMP_NUM_THREADS=2 independent/window/cert_tests
make -C independent/colony
OMP_NUM_THREADS=8 independent/colony/colony_verifier --L 1 --R 13 --H 7 --D 4 --theta 11/4 --s 63/25 --scale 10000000
python3 -B independent/colony/tests/run_selftests.py --bin independent/colony/colony_verifier --skip-mc
```

The independent replay gives the same upper residual and the independent exit-mass bound 9891396/10000000 < 1. The exit-mass numerators differ because the two implementations round at different stages. [Verification and controls](audits.md)

## Prior work

Alm and Parviainen used a walk-counting transition matrix for the lower bound and a first-event recursion on a fixed rectangle for the upper bound. Their separate simulation-based estimates refer to a different type of guarantee. The two-by-two rectangle starts with one infected corner. The exact expected time to hit x=2, divided by two, is 13/18. The subset recursion in `small_boxes.py` reproduces the corresponding entry of Table 3. Alm and Deijfen subsequently simulated planar first-passage times. OpenAI’s September 24, 2026 preprint, *Strict convexity and differentiability of the planar exponential first-passage limit shape*, studies regularity of the limiting norm. [Alm and Parviainen](https://doi.org/10.1017/S0963548302005266) · [Alm and Deijfen](https://arxiv.org/abs/1412.5924) · [Limit-shape preprint](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026)

The prior-art search and a check of 13 citing works covered the original paper, its subsequent simulation study and width-two ladder results. We found no intervening rigorous numerical bound improving either reported endpoint for this model. [Original search](initial-search.md) · [Completed search](prior-work.md)
