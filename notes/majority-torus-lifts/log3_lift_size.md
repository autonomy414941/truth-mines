# w-8, 2026-12-23 (third log): every lift is quasi-polynomially large; what that explains; constant error; routes closed

Continues the two earlier logs of this date. Target status unchanged: unresolved, no PR, no Lean.
Labels: `argument`, `computation`, `literature`. Notation as before: `tdeg_e(f)` is the torus degree at
error `e`; `P` is a real polynomial of degree `<= d` with `dist(P(x) - f(x)/2, Z) <= e` on the cube;
`Q = 2P`, and `G` is the integer function nearest to `Q`, so `G = f (mod 2)` and `|Q - G| <= 2e`.
Fourier coefficients are for the characters `chi_S(x) = (-1)^{|x cap S|}` and the uniform measure.

## 1. Lift-size lemma (`argument`; the two identities used were checked by brute force, `computation`)

For `T` a set of `j` coordinates and `y` a point on the other coordinates put
`D_T h(y) = sum_{S subset T} (-1)^{j-|S|} h(y u S)`.

**Lemma.** If `2^{j+1} e <= 1/2`, then for every `T` with `|T| = j`

    4^j sum_{S contains T} Qhat(S)^2  =  E_y[(D_T Q)^2]  >=  (1/4) Pr_y[ D_T f(y) odd ],

and therefore, with `I_j(f) = sum_{|T|=j} Pr_y[D_T f(y) odd]`,

    ||Q||_2^2  >=  I_j(f) / (4^{j+1} C(d, j)).

Proof. `D_T chi_S = (-2)^j chi_S` if `T subset S` and `0` otherwise, which gives the equality. `D_T G(y)` has
the parity of `D_T f(y)`; where that is odd, `|D_T G(y)| >= 1`, and `|D_T Q - D_T G| <= 2^j 2e <= 1/2`. Sum over
`T` and use `sum_T sum_{S contains T} Qhat(S)^2 = sum_S C(|S|, j) Qhat(S)^2 <= C(d, j) ||Q||_2^2`.

The bound holds for every approximant, hence for every choice of integer shift: it is not a statement about
one representative.

**Majority.** For a threshold `r`, `D_T THR_r(y) = C(j-1, r-|y|-1) (mod 2)` (checked for `n <= 9`), odd on
the layer `|y| = r - 1` for every `j >= 1`. For majority that layer has probability at least `0.49/sqrt(n)`
when `n >= 16` and `j <= sqrt(n)` (`computation` for `n` up to `10^4`), and `C(n,j)/C(d,j) >= (n/d)^j`. So

    ||Q||_2  >=  (n/4d)^{j/2} / (3 n^{1/4}),      j = floor(log2(1/e)) - 2   (if j <= sqrt(n)).

At `e = 1/(20n)`: `j >= log2(n) + 1`, so the L2 norm, and with it the range of integer shifts, is at least
`n^{(1/2) log2(n/4d)}` up to a polynomial factor. Consequences:

- An approximant whose values are bounded by `n^{a log2 n}` with `a < 1/2` has degree at least about
  `n^{1-2a}/6`; a polynomially bounded one has degree `Omega(n)`. This is a quantitative form, in the
  small-error regime, of the statement on the card that a low-degree approximant must use integer shifts in a
  wide range. I did not check whether `arXiv:2610.19174` or `arXiv:2607.12346` already contain it; the
  elementary bound through approximate degree gives only `d (M + 1) >= c n` for lift size `M`.
- The same holds for the weight tests `[|x| = c mod p]`: for `j` a power of two the derivative is odd on
  about a `2/p` fraction of all points (`computation` for `p = 3, 5, 7`, `n = 12`).
- Lift size times error is always large: `M e >= (n/16d)^{j/2}/poly(n) >> 1`.
- It is **not** a degree lower bound by itself. Subtracting integer monomials from the top degree downward
  gives every approximant a representative with `|Phat(S)| <= 2^{-|S|-1}`, hence
  `||P||_2^2 <= sum_{s<=d} C(n,s) 4^{-s-1}`, and the lemma is consistent with this for every `d >= j`. The
  consistency threshold is again `d = log2(1/e) - O(1)`: the same barrier as in the first log.

## 2. What the lift size explains (`argument`)

**Products of approximants cannot be iterated.** If `P_i = f_i/2 + z_i + e_i` with `|f_i/2 + z_i| <= M_i` and
`|e_i| <= eps_i`, then `2 P_1 P_2` approximates `f_1 f_2 / 2` modulo one with error
`2 (M_1 eps_2 + M_2 eps_1 + eps_1 eps_2)`. By the lemma `M e >> 1` for majority and for every weight test,
so the rule gives nothing. In particular "the middle layer as an AND over `log n / log log n` small primes,
by multiplying approximants of the single-prime tests" is ruled out for a structural reason, not only by the
cost count noted earlier on the card.

**What does work, and what it costs.** A real coefficient may be changed freely in front of an *exactly*
Boolean product. For odd primes `p_1 != p_2`, a linear form `L` and real `beta`:
`beta [p_1 | L][p_2 | L] = (b/p_1^l) R_1(L) [p_2 | L] + error`, where `R_1 = [p_1 | L] (mod p_1^l)` is an
integer polynomial; expand `R_1(L(x))` into monomials `x^T`, and round each coefficient
`b r_T / p_1^l (mod 1)` to a multiple of `p_2^{-l'}` in front of `x^T R_2(L)`. The second precision must
satisfy `p_2^{l'} > (number of monomials)/e`, that is `l' log p_2 ~ deg(R_1) log n`: the logarithm of the size
of the first-stage lift. With modulus-amplifying polynomials of degree `O(p l)` the total degree is about
`4 p_1 p_2 log(1/e) log n / (log p_1 log p_2)`, in agreement with
the cost "two odd primes cost about `p_1 p_2 log n`" recorded earlier. By the lemma the size of the
first-stage lift cannot be reduced, so in every scheme of this kind **each change of prime multiplies the
degree by about `p log n / log p`**. A bounded number of changes gives a polylogarithm (my reading of why
constant depth gives polylogarithmic torus degree; I did not compare with the proof in the source). The
Chinese-remainder route needs `log n / log log n` changes and costs more than `n`. Error reduction for the
middle layer through random moduli with `r` prime factors costs at least about `1/delta` for error `delta`.

**Spectral norm for any prime.** A real function that is a combination of characters `e(<a,x>/p)` (prime
`p`) with coefficient mass `C` has torus degree `O(p log_p^2(C n / e))`: sample atoms, round each real table
to multiples of `p^{-l}`, as in Section 5 of the note of `#1197`. The parity sparsity of the second log is
the case `p = 2`, and `#1197` is the case `p ~ n^{1/3}` with `C` polynomial, after the lift has been chosen
to move the spectrum. Norms multiply under products, so exact integer-valued functions of small norm can be
fed into integer polynomials: for instance the number `c(x)` of odd parities in a family of `s` parities has
mass `<= s`, and `[c(x) = 0 mod 3]/2` has torus degree `O(log s log^2(1/e) + log(n/e))`. The reason this
does not reach majority is the same in every version tried: the weight is cheap only modulo one prime power
at a time.

## 3. Constant error (`argument`; constants checked by `computation` up to `n = 2^22`)

- `tdeg_{1/8}(EXACT_j on n bits) = O(log n)`: with `L = |x| - j` and `P_0` the primes in `(q, 16q]`,
  `q ~ log n`, the average over `p in P_0` of `[p | L]/2` is `1/2` at `L = 0` and at most
  `(log_q n)/(2|P_0|) <= 1/16` otherwise; each summand is a real multiple of a test modulo one prime.
  In general `tdeg_delta(EXACT_j) = O(log(n)/delta)`.
- So integer shifts reduce the parity-basis coefficient mass of the middle layer from `2^{n/2}/poly(n)`
  (no shift) to quasi-polynomial at constant error. Known bounds for the middle layer:
  `2 log_3(1/delta) - O(1) <= tdeg_delta(EXACT_{n/2}) <= min(O(log(n)/delta), O(n^{1/3}))`. Since majority and
  the middle layer are equivalent up to a factor `n` in the error (first log), **the torus route is an
  error-reduction question: can the error of the middle layer be brought from `1/8` to `1/n^2` at
  polylogarithmic cost?**
- Error cannot be reduced by composition. A polynomial `A` with `A(t+1) - A(t)` an integer for all real `t`
  is `ct + const` with `c` an integer, and an integer slope multiplies the error. Integer polynomials of an
  exact integer numerator are available only for approximants with dyadic (or `p`-adic) coefficients, which
  is the mechanism of Section 2. All error reductions I know re-randomize, and for the middle layer that
  means moduli with several prime factors.
- For majority itself at constant error I know only a lower bound that tends to infinity extremely slowly
  (Ramsey symmetrization, ruled out earlier as a route) and the upper bound `O(n^{1/3})`. A
  superpolylogarithmic lower bound at any error `>= 2^{-polylog(n)}` would suffice for the target.

## 4. Further routes closed (`argument`)

- **Norm of the exponential.** For `h` with coefficient mass `A(h)` in the parity basis,
  `A(e^{2 pi i h}) <= exp(2 pi A(h))`, and one parity term contributes a factor of mass at most `sqrt(2)`. But
  every sign function has mass at most `2^{n/2}`, so this method can give at most sparsity `n` and
  mass `0.055 n`, below the bound `1/(32 e^2)` of the second log.
- **Recursion on one coordinate for the least-squares problem.** Write a lift as `(z_0, z_1)` on
  `x_k = 0, 1`, `s = z_0 + z_1`, `delta = z_1 - z_0`. With `W_d` the Fourier weight above level `d` and `L_d`
  its minimum over lifts: `L_d(f) = (1/4) min [ W_d(s) + W_{d-1}(delta) ]` over integer `s, delta` that are
  both lifts of the derivative `D_k f` and satisfy `s - delta = 2 f_0 (mod 4)`. Dropping the coupling gives
  `L_d(f) >= (L_d(D_k f) + L_{d-1}(D_k f))/4`, whose fixed point is `3^{-d}`: unrolled, this is exactly the
  bound `3^{-d/2}` of the first log. Any improvement must use the coupling modulo four; its obvious use
  returns only `L_d(f) >= L_d(f_0)/2`.
- **Averages of integer dual vectors.** A random integer combination of the alternating vectors of
  subcubes with independent coefficients gives back the sum of the single-subcube bounds, nothing more.
  The exact statement is: the squared Euclidean distance from `f/2` to the lattice of integer functions
  modulo polynomials of degree `<= d` equals `lim_{s -> infinity} (pi s^2)^{-1} ln(1 / E_v[(-1)^{<v,f>}])`,
  `v` a discrete Gaussian of width `s` on the lattice `N_d` of integer vectors orthogonal to degree `<= d`
  (Poisson summation). `N_d` has the structure `N_d(k) = {(u - b, b) : u in N_d(k-1), b in N_{d-1}(k-1)}`.
  A proof of the least-squares conjecture of the second log along these lines would need bounds on these
  twisted theta sums at width at least `2^{d/2}`; not attempted.

## 5. Data added (`computation`)

Least squares over lifts, 7 bits, degree 2 (minimum of the sum of squared high coefficients `a_S`, value
without lift in brackets): threshold 1: `99 (99)`, optimal; threshold 4 (majority): best lift found `448
(1296)`, not proved optimal within the time limit; thresholds 2 and 3: not solved, no lift better than the
trivial one was found (`372`, `771`). The value `448/4^7` equals `112/4^6`, the optimum for threshold 3 on 6
bits.

## 6. What stalled, and what would unblock

Stalled: every argument found loses a factor two in the error per unit of degree, or equivalently per
factor two of sparsity or of lift size, and restrictions to OR-like functions are capped at `O(log(n/e))`.
The lemma above adds that lifts are necessarily huge, which rules out all approaches through bounded lifts
or through products of approximants, in both directions.

Would unblock a lower bound: (a) an argument for the least-squares problem that uses the coupling modulo
four of Section 4; (b) any lower bound for majority or the middle layer at constant error; (c) a bound on
the twisted theta sums of Section 4.

Would kill the route: a way to change primes at cost below the factor `log n` of Section 2, for instance a
second-stage rounding that does not have to resolve the full size of the first-stage lift.
