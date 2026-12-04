# Verification

The manuscript proves the inequalities for all orders. The executable checks use exact rational arithmetic for the scalar estimates, polynomial identities and small controls. From this directory run

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
python3 -E -B -O clock_controls.py
```

The author's verifier reconstructs the moments of rational Laplace transforms, including an oscillatory density, a mixture with an atom at zero, and a signed transform that fails positivity. It checks Charlier orthogonality by Newton differences, transfers Poisson mass using symbolic weights of the form $a+b e^{-r}$, and checks the order and first unmatched coefficient of diagonal Padé approximants.

An independent Claude Opus 5.5 session wrote the second verifier from the mathematical check specifications with no access to the manuscript or the author's code. It derives exponential and trigonometric-constant enclosures, certifies the factorial estimate with a ratio bound, calculates Poisson inner products, and checks interpolation, Padé and dilation controls. All 38 positive checks and 15 deliberately false controls gave the expected answers. Finite tests of the dilation multiplicity complement the all-frequency proof in the manuscript.

A separate blind implementation, `clock_controls.py`, tests seven groups of small examples. They include mixed real and complex poles, an atom at zero, negative Hankel minors for signed densities, and discrete laws composed with the exponential Laplace transform. All seven groups passed. Its nonnegative numerator and factored denominator give a sufficient certificate for the probability generating functions used in these examples.

A separate Claude Opus 5.5 manuscript review returned **ACCEPT** after auditing the Laplace inversion, zero budgets, both compactness arguments, harmonic coverage, Hermite interpolation, constants, Poisson tail transfer and Padé endpoint. Its recommendations on the zeroth moment, conditioning, factorial notation and the attribution of the harmonic upper bound have been incorporated. The upper constant one comes from the cited construction.

## Blind proof reconstruction

A reviewer given the intermediate mathematical statements independently obtained the harmonic-coverage inequality, the Charlier interpolation estimate with constant 12, and positive weights for the Poisson quadrature. It identified the passage from harmonic coverage to the two asymptotic constants as requiring a separate argument. The manuscript states and proves this passage as the zero-count transfer lemma.

A further Claude Opus 5.5 session received the statement of that lemma, without the manuscript, its proof, or any code. It derived a stronger version that counts the whole set where the limiting characteristic function is nonzero. Here is its argument. Write $\psi_n$ for the characteristic function of the standardized variable and $\psi$ for its weak limit's characteristic function. On any compact interval $I$ where $|\psi|>0$, uniform convergence gives $\psi_n/\psi\to1$ uniformly. Choose a continuous phase of $\psi$ on $I$ and add the principal argument of $\psi_n/\psi$ to obtain a continuous phase $\theta_n$ with bounded endpoint difference. In the notation of the lemma the real part being counted is

$$
 |\psi_n(t)|\cos(d_n t+\theta_n(t)).
$$

Its phase grows by at least $d_n|I|-O_I(1)$ between the endpoints. The intermediate value theorem forces at least $d_n|I|/\pi-O_I(1)$ distinct zeros on $I$. Exhausting the open set by finite disjoint unions of compact intervals proves the transfer bound. Together with harmonic coverage this gives the constants $1/3$ and $3$.

Two broader blind trials had narrower outcomes. One recovered the finite continuous inequality and the order of the discrete upper bound, with a larger constant. An additional trial given the full theorem statements together reached the model's output limit and returned no mathematical verdict. The separate reconstructions above cover the strengthened constants.

## Literature search

The two prior-work files are the unedited outputs of the repository's prior-art checker. Supplemental Hexagon searches for matrix-exponential distributions, clock concentration, rational Laplace transforms and absolute monotonicity returned no matches. OpenAlex citing lists for both Battagliola–Peralta papers, Horváth–Horváth–Telek and Lóczi–Ketcheson were checked. A supplemental DataCite search and the Zenodo source record identified Shimizu's fixed-order single-pole theorem.
