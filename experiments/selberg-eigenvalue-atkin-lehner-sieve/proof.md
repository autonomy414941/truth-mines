# Proof

This file proves the statements of `README.md`. Sections 1 to 5 are mathematics. Section 6
explains why the numbers printed by the scripts are rigorous enclosures. Section 7 lists
what is taken from the literature.

Throughout, `N` and `M` are squarefree positive integers, `omega(M)` is the number of
primes of `M`, and all Maass forms have weight 0 and trivial character.

## 1. Classes of Maass forms and the newform sieve

### 1.1 The group

`PGL_2(R)` acts on the upper half plane `H` by `z -> (az+b)/(cz+d)` when `ad-bc > 0` and
by `z -> (a conj(z) + b)/(c conj(z) + d)` when `ad-bc < 0`.

For `Q | M` let `W_Q` be any integer matrix `[[Qa, b], [Mc, Qd]]` of determinant `Q`.
The set of these matrices is one coset `W_Q Gamma_0(M) = Gamma_0(M) W_Q` in `PGL_2(R)`,
`W_Q W_Q'` lies in the coset of `W_Q''` with `Q'' = Q Q' / gcd(Q, Q')^2`, and `W_Q^2`
is in `Gamma_0(M)`. Let `V = diag(-1, 1)`, the map `z -> -conj(z)`. Conjugation by `V`
preserves `Gamma_0(M)` and each coset `W_Q Gamma_0(M)`. Hence

    Gamma_M = union over Q | M and e in {0, 1} of W_Q Gamma_0(M) V^e

is a discrete subgroup of `PGL_2(R)` that contains `Gamma_0(M)` as a normal subgroup with
quotient `(Z/2)^(omega(M)+1)`. Its orientation preserving part is
`Gamma_M^+ = Gamma_0^*(M)`, the union of the cosets `W_Q Gamma_0(M)`. The elements of
the coset `W_Q Gamma_0(M) V` are the maps given by the integer matrices
`[[Qa, b], [Mc, Qd]]` of determinant `-Q`.

A *class* of level `M` is a pair `(eps, delta)` with `eps = (eps_p)` a choice of sign for
each prime `p | M` and `delta` in `{0, 1}`. Put `eps_Q = prod_{p | Q} eps_p`. The class
defines the character

    chi(W_Q gamma V^e) = eps_Q (-1)^(e delta)        (gamma in Gamma_0(M))

of `Gamma_M`. A function `f` on `H` satisfies `f(T z) = chi(T) f(z)` for all `T` in
`Gamma_M` exactly when `f` is `Gamma_0(M)`-invariant, `f(W_p z) = eps_p f(z)` for all
`p | M`, and `f(-conj z) = (-1)^delta f(z)`.

### 1.2 Decomposition into classes of newforms

For `lambda > 0` let `A(M, lambda)` be the space of Maass cusp forms on `Gamma_0(M)` with
Laplace eigenvalue `lambda`. It is finite dimensional. The operators `f -> f o W_p`
(`p | M`) and `f -> f o V` are commuting self-adjoint involutions of `A(M, lambda)`, so
`A(M, lambda)` is the orthogonal direct sum of the subspaces `A(M, lambda)^(eps, delta)`
of the forms in the class `(eps, delta)`.

Let `A_new(L, lambda)` be the orthogonal complement in `A(L, lambda)` of the span of the
spaces `iota_l A(L', lambda)`, `l L' | L`, `L' < L`, where `(iota_l f)(z) = f(l z)`. Then
([BS07], section 2.3, where it is called well known)

    A(M, lambda) = direct sum over L | M and l | M/L of iota_l A_new(L, lambda).      (1.1)

**Lemma 1.1.** For every class `(eps, delta)` of level `M` and every `lambda > 0`,

    dim A(M, lambda)^(eps, delta) = sum over L | M of dim A_new(L, lambda)^(eps|L, delta),

where `eps|L` is the restriction of `eps` to the primes of `L`.

*Proof.* Fix `L | M` and let `X_L` be the sum of the `iota_l A_new(L, lambda)`,
`l | M/L`. The involutions of level `L` map oldforms to oldforms and are self-adjoint, so
they preserve `A_new(L, lambda)`; let `f` be in `A_new(L, lambda)`.

*The map `V`.* `iota_l` commutes with `V`.

*A prime `q | L`.* Let `W = [[qa, b], [Mc, qd]]` have determinant `q`, and `l | M/L`.
Then `diag(l, 1) W = W' diag(l, 1)` with `W' = [[qa, lb], [(M/l)c, qd]]`, an integer
matrix of determinant `q` whose lower left entry is divisible by `L`. So `W'` is a
matrix `W_q` of level `L`, and `(iota_l f) o W = iota_l (f o W')`.

*A prime `p | M/L`.* Let `W = [[pa, b], [Mc, pd]]` have determinant `p`, and let
`l | M/L` be prime to `p`. Then `diag(l, 1) W = gamma diag(lp, 1)` with
`gamma = [[a, lb], [Mc/(lp), pd]]`, an integer matrix of determinant 1 whose lower left
entry is divisible by `L`. So `(iota_l f) o W = iota_(lp) f`, and since `W^2` is in
`Gamma_0(M)` also `(iota_(lp) f) o W = iota_l f`.

By (1.1), `X_L` is isomorphic to the tensor product of `A_new(L, lambda)` with a space
that has the basis `(e_l)`, `l | M/L`. Under this isomorphism `V` and the `W_q`, `q | L`,
act on the first factor as they do in level `L`, and `W_p`, `p | M/L`, acts on the second
factor by exchanging `e_l` and `e_(lp)`. The second factor is the tensor product over
`p | M/L` of two dimensional spaces on which `W_p` is the exchange of the basis vectors,
so every choice of signs for the `p | M/L` occurs in it exactly once. Hence the part of
`X_L` in the class `(eps, delta)` has the dimension of `A_new(L, lambda)^(eps|L, delta)`.
Summing over `L` gives the lemma, because (1.1) is a decomposition into subspaces that
are stable under all the involutions. QED

For a function `h` on the spectral parameters put

    S_cusp(M, eps, delta) = sum over an orthonormal basis f of the cusp forms of the
                            class (eps, delta) of level M of h(r_f),
    S_new(N, eps, delta)  = the same sum over the newforms of the class,

where `lambda_f = 1/4 + r_f^2`, and `r_f` is real or `r_f = i t` with `0 < t < 1/2`
(an *exceptional* form, `lambda_f < 1/4`). Lemma 1.1 says that
`S_cusp(M, eps|M, delta) = sum over L | M of S_new(L, eps|L, delta)` for every `M | N`,
and Moebius inversion on the divisors of `N` gives

    S_new(N, eps, delta) = sum over M | N of mu(N/M) S_cusp(M, eps|M, delta).          (1.2)

**Corollary 1.2.** If for every divisor `L` of `N` no class of level `L` contains an
exceptional newform, then the Laplacian on `Gamma_0(N) \ H` has no eigenvalue in
`(0, 1/4)`.

*Proof.* The discrete spectrum consists of the cusp forms and of the residues of
Eisenstein series. The involutions `W_p` and `z -> -conj z` commute with the Laplacian
and with each other on functions on `Gamma_0(N) \ H`, so `L^2(Gamma_0(N) \ H)` is the
orthogonal sum, over the classes `(eps, delta)` of level `N`, of the spaces of the
functions that transform under `Gamma_N` with the character `chi` of the class
(section 1.1), and the discrete spectrum splits accordingly. Section 3.5 shows for each
class that the only residue is the constant function, with eigenvalue 0, in the class
with all `eps_p = 1` and `delta = 0`. A cusp form
with eigenvalue `lambda < 1/4` gives by (1.1) a nonzero space `A_new(L, lambda)` for some
`L | N`, and this space is the direct sum of its parts in the classes of level `L`. QED

## 2. The trace formula of Booker and Strömbergsson

A pair `(g, h)` is of *trace class* when `g` is even, continuous and absolutely
integrable on `R`, `h(r) = int g(u) e^(iru) du`, and for some `c > 0` the function `h` is
analytic in the strip `|Im r| < 1/2 + c` with `h(r) = O((1 + |r|)^(-2-c))` there.

**Theorem 2.1** ([BS07], Theorem 2 and (2.37), in the form restated in [BLS], section
"Statement and proof of the full Selberg trace formula"). Let `Gamma` be a discrete
subgroup of `PGL_2(R)` with `Gamma \ H` noncompact of finite area and
`Gamma^+ = Gamma ∩ PSL_2(R)` different from `Gamma`, and let `chi` be a unitary character
of `Gamma`. Let `r_j`, `j >= 1`, be the spectral parameters of an orthonormal basis of
the discrete spectrum of the Laplacian on the functions with `f(T z) = chi(T) f(z)`,
`T in Gamma`, that are square integrable on `Gamma \ H`. Then for every pair `(g, h)` of
trace class

    sum_j h(r_j) = I + NEl + El + Cu + Eis,

with the following terms.

    I   = Area(Gamma \ H) / (4 pi) * int_R h(r) r tanh(pi r) dr.

    NEl = sum over the classes {T} in M, T not elliptic, of
          (log N(T_0) / [Z(T) : [T_0]]) * chi(T) * g(log N(T))
          / (N(T)^(1/2) - sgn(det T) N(T)^(-1/2)).

    El  = sum over the classes {T} in M, T elliptic, of
          chi(T) / (2 |Z(T)| sin(theta(T))) * int_R e^(-2 theta(T) r) / (1 + e^(-2 pi r)) h(r) dr.

    Cu  = (sum over j in C with k(j) = j of chi(T_(j,0)))
              * { h(0)/8 + (1/4pi) int_R h(r) (psi(1/2 + ir) - psi(1 + ir)) dr }
          + (g(0)/4) * ( sum over j with k(j) = j and v in {0, 1} of chi(T_(j,v)) log c_(j,v)
                         - 2 sum over j not in C of log |1 - chi(T_j)| )
          + (|C|/2) * { h(0)/4 - g(0) log 2 - (1/2pi) int_R h(r) psi(1 + ir) dr }.

    Eis = (1/4pi) int_R h(r) (phi'/phi)(1/2 + ir) dr - (1/4) h(0) tr Phi(1/2).

Here `psi` is the logarithmic derivative of the Gamma function, and:

* `M` is the set of the `T` in `Gamma` that fix no cusp of `Gamma^+`; the sums are over
  the `Gamma`-conjugacy classes in `M`; `Z(T)` is the centraliser of `T` in `Gamma`.
* A non-elliptic `T` in `M` is conjugate in `PGL_2(R)` to `diag(alpha, 1)` with a unique
  `alpha` in `(-inf, -1]` or `(1, inf)`, and `N(T) = |alpha|`. `T_0` is any hyperbolic
  element or glide reflection in `Z(T)`, `[T_0]` is the cyclic group it generates, and
  the ratio `log N(T_0) / [Z(T) : [T_0]]` does not depend on the choice of `T_0`.
* An elliptic `T` is conjugate in `PGL_2(R)` to the rotation matrix
  `[[cos t, sin t], [-sin t, cos t]]` with a unique `t = theta(T)` in `(0, pi/2]`.
* `eta_1, ..., eta_kappa` represent the cusps of `Gamma^+`; `N_j` in `PSL_2(R)` maps
  `eta_j` to infinity so that the stabiliser of `eta_j` in `Gamma^+` is generated by
  `T_j = N_j^(-1) [[1, -1], [0, 1]] N_j`; `C` is the set of the `j` with `chi(T_j) = 1`.
* `V` is a fixed element of `Gamma - Gamma^+`; `V eta_j = U_j eta_(k(j))` with `U_j` in
  `Gamma^+`, and `U_j = V N_j^(-1) [[-1, x_j], [0, 1]] N_(k(j))` for a real `x_j`. For
  `k(j) = j` and an integer `v`, `T_(j,v) = N_j^(-1) [[-1, x_j + v], [0, 1]] N_j` is a
  reflection in `Gamma` that fixes `eta_j`; its other fixed point is `V_2 eta_k` with
  `V_2` in `Gamma^+`, and `c_(j,v) > 0` is the lower left entry of `N_j V_2 N_k^(-1)`,
  taken with determinant 1.
* For `j` in `C` let `E_j(z, s)` be the Eisenstein series of `(Gamma^+, chi)` at `eta_j`,
  and `E_j^Gamma(z, s) = E_j(z, s) + chi(V^(-1)) E_j(V z, s)`. `R` is a subset of `C`
  that contains exactly one of `j`, `k(j)` when `k(j) != j`, and contains a `j` with
  `k(j) = j` exactly when `chi(V^(-1) U_j) = 1`. The functions `phi_(j,l)`, `j, l in R`,
  are determined by `E_j^Gamma(z, 1-s) = sum_(l in R) phi_(j,l)(1-s) E_l^Gamma(z, s)`,
  `Phi = (phi_(j,l))`, and `phi = det Phi`.

## 3. The terms for a class

Fix a squarefree `M`, a class `(eps, delta)` of level `M`, and apply Theorem 2.1 to
`Gamma = Gamma_M` with the character `chi` of section 1.1. The discrete spectrum consists
of the cusp forms of the class and, when `chi` is trivial, of the constant function, for
which `r = i/2`. So

    S_cusp(M, eps, delta) = I + NEl + El + Cu + Eis - [chi trivial] h(i/2).            (3.1)

### 3.1 The identity term

`Gamma_0(M) \ H` has area `(pi/3) prod_{p | M} (p + 1)` and `Gamma_M` contains
`Gamma_0(M)` with index `2^(omega(M)+1)`, so

    I = prod_{p | M} (p + 1) / (24 * 2^omega(M)) * int_R h(r) r tanh(pi r) dr.

### 3.2 From conjugacy classes of `Gamma_M` to orbits of `Gamma_0(M)`

For `T` in `Gamma_M` non-elliptic and fixing no cusp, and a subgroup `Z` of finite index
in `Z(T)`, put `vol(Z) = log N(S) / [Z : [S]]` for a hyperbolic element or glide
reflection `S` of `Z`.

**Lemma 3.1.** `vol(Z)` does not depend on `S`, and `vol(Z') = [Z : Z'] vol(Z)` for a
subgroup `Z'` of finite index in `Z`.

*Proof.* `Z` preserves the axis of `T`. Let `Z_1` be the subgroup of the elements of `Z`
that preserve the direction of the axis; its index in `Z` is 1 or 2. An element of `Z_1`
moves the points of the axis by a signed distance `tau`, `tau` is a homomorphism from
`Z_1` to `R` with discrete image `tau_0 Z` and finite kernel, and `|tau(S)| = log N(S)`
for `S` in `Z_1`; a glide reflection or hyperbolic element `S` of `Z` lies in `Z_1`. So
`[Z : [S]] = [Z : Z_1] |ker tau| log N(S) / tau_0`, and
`vol(Z) = tau_0 / ([Z : Z_1] |ker tau|)`. The second claim follows by using an `S` in
`Z'` for both groups. QED

**Lemma 3.2.** Let `G_0` be a subgroup of finite index in a group `G`, and let `C` be a
`G`-conjugacy class. Let `T_1, ..., T_n` represent the orbits of `G_0` on `C` under
conjugation. Then `sum_i [Z_G(T_i) : Z_G(T_i) ∩ G_0] = [G : G_0]`.

*Proof.* Fix `T` in `C`. The map `x -> x T x^(-1)` identifies `C` with `G / Z_G(T)`, so
the orbits of `G_0` on `C` are the double cosets `G_0 x Z_G(T)`. The double coset of `x`
is the union of `[Z_G(T) : Z_G(T) ∩ x^(-1) G_0 x]` right cosets of `G_0`, and this index
equals `[Z_G(T') : Z_G(T') ∩ G_0]` for `T' = x T x^(-1)`. QED

By the two lemmas, for a non-elliptic class `C` of `Gamma_M` in the set `M` of Theorem
2.1 with representative `T`,

    log N(T_0) / [Z(T) : [T_0]] = 2^(-omega(M)-1) * sum_i vol(Z(T_i) ∩ Gamma_0(M)),     (3.2)

the sum being over representatives `T_i` of the orbits of `Gamma_0(M)` on `C`. In the
same way, for an elliptic class,

    1 / |Z(T)| = 2^(-omega(M)-1) * sum_i 1 / |Z(T_i) ∩ Gamma_0(M)|.                     (3.3)

The numbers `chi(T)`, `N(T)`, `theta(T)` and `det T` are constant on `C`, and `C` lies in
one coset `W_Q Gamma_0(M) V^e`, because the quotient of `Gamma_M` by `Gamma_0(M)` is
abelian. So `NEl` and `El` are `2^(-omega(M)-1)` times sums over the orbits of
`Gamma_0(M)` (acting by conjugation) on the cosets.

### 3.3 Orbits and binary quadratic forms

Fix `Q | M` and `sigma` in `{1, -1}`. The elements of the coset `W_Q Gamma_0(M)` (for
`sigma = 1`) or `W_Q Gamma_0(M) V` (for `sigma = -1`) are given by the integer matrices

    T~ = [[Qa, b], [Mc, Qd]],    det T~ = sigma Q,

and `T~`, `-T~` give the same element. The trace of `T~` is `Q s` with `s = a + d`; take
`s >= 0`. To `T~ = [[a', b'], [c', d']]` attach the binary quadratic form

    F(x, y) = c' x^2 + (d' - a') x y - b' y^2,

of discriminant `(a' + d')^2 - 4 det T~ = Q^2 s^2 - 4 sigma Q =: Delta`. The roots of `F`
are the fixed points of `T~`. For `eta` in `SL_2(Z)` the form of `eta T~ eta^(-1)` is
`F o eta^(-1)`.

**Lemma 3.3.** For fixed `Q`, `sigma` and `s >= 0`, the map `T~ -> F` is a bijection from
the integer matrices `[[Qa, b], [Mc, Qd]]` of determinant `sigma Q` and trace `Q s` to the
integral forms `F = [A, B, C]` of discriminant `Delta = Q^2 s^2 - 4 sigma Q` with `M | A`.

*Proof.* The map is injective because the trace is fixed. Let `F = [A, B, C]` have
discriminant `Delta` and `M | A`. Then `B^2 = Delta + 4AC` is congruent to `Q^2 s^2`
modulo 4 and divisible by `Q`, so `B` is congruent to `Q s` modulo 2 and `Q | B`
(`Q` is squarefree). Put `T~ = [[(Qs - B)/2, -C], [A, (Qs + B)/2]]`. Its determinant is
`(Q^2 s^2 - B^2)/4 + AC = sigma Q`. Its diagonal entries are divisible by `Q`: this is
clear for odd `Q`; for `Q = 2Q'`, `B = 2B'`, the relation
`B'^2 = Q'^2 s^2 - 2 sigma Q' + AC` with `A` even gives `B' = Q' s` modulo 2, so
`Q' s ± B'` is even and divisible by the odd number `Q'`. QED

*Which elements fix a cusp.* The cusps of `Gamma_0^*(M)` are the rational points and
infinity. `T~` fixes a rational point exactly when `Delta` is a square. Since `Q` is
squarefree, `Delta = Q (Q s^2 - 4 sigma)` is a square only if `Q | 4`, and then only for
`(Q, sigma, s) = (1, 1, 2)` (the identity and the parabolic elements) and `(1, -1, 0)` (the reflections
conjugate to `z -> -conj z + v`). All other elements are in the set `M` of Theorem 2.1.
They are elliptic when `sigma = 1` and `Q s^2 < 4`, reflections when `sigma = -1` and
`s = 0`, glide reflections when `sigma = -1` and `s >= 1`, and hyperbolic when
`sigma = 1` and `Q s^2 > 4`.

*Norm and kernel.* For a non-elliptic element, `T~ / sqrt(Q)` has the eigenvalues
`e^(u/2)` and `sigma e^(-u/2)` with

    u = u_(Q,sigma,s) = 2 log( (s sqrt(Q) + sqrt(Q s^2 - 4 sigma)) / 2 ),

so `N(T) = e^u` and `N(T)^(1/2) - sigma N(T)^(-1/2) = sqrt(Q s^2 - 4 sigma)`. For
`sigma = -1`, `s = 0` this gives `u = 0` and the value 2.

*Centralisers.* Let `s >= 1`. An `eta` in `Gamma_0(M)` commutes with `T` in `PGL_2(R)`
exactly when `eta T~ eta^(-1) = T~` (the sign `-` is excluded by the trace), that is,
when `F o eta = F`. So `Z(T) ∩ Gamma_0(M)` is the image in `PSL_2(Z)` of the group
`Aut_M(F)` of the automorphs of `F` in `Gamma_0(M)`. For `Delta > 0` this image is
infinite cyclic, generated by a hyperbolic `T_0'`, and
`vol(Z(T) ∩ Gamma_0(M)) = log N(T_0')`. For `s = 0`, `eta` commutes with `T` exactly when
`F o eta = ± F`.

**Lemma 3.4.** Let `F_0` be a primitive form of discriminant `d`, `g >= 1`, and let `X`
be the set of the `Gamma_0(M)`-orbits of forms `F` in the `SL_2(Z)`-orbit of `g F_0` with
`M | F(1, 0)`. Let `rho_p = p + 1` if `p | g` and `rho_p = 1 + (d/p)` otherwise, with the
Kronecker symbol.

(a) If `d > 0` is not a square, let `eps_d > 1` generate the group of the automorphs of
`F_0` in `PSL_2(Z)`, as an eigenvalue. Then
`sum over X of log N(T_0'(F)) = 2 log(eps_d) prod_{p | M} rho_p`.

(b) If `d < 0`, let `w(d)` be the number of automorphs of `F_0` in `SL_2(Z)`. Then
`sum over X of 2 / |Aut_M(F)| = (2 / w(d)) prod_{p | M} rho_p`.

*Proof.* The condition `M | (g F_0 o gamma)(1, 0)` depends only on the first column of
`gamma` modulo `M` up to units, that is, on the point of the projective line over `Z/M`
that corresponds to the coset `gamma Gamma_0(M)`. Let `Y` be the set of the points `P` of
this projective line with `g F_0(P) = 0`. By the Chinese remainder theorem
`|Y| = prod_{p | M} rho_p`: for `p | g` every point of the projective line over `F_p`
counts, and otherwise the number of the zeros of `F_0` on it is `1 + (d/p)` (for `p = 2`
it is 2, 0, 1 for `d = 1`, `d = 5` modulo 8 and `d` even). The forms `g F_0 o gamma` and
`g F_0 o gamma'` are in the same `Gamma_0(M)`-orbit exactly when
`gamma' in A gamma Gamma_0(M)` with `A = Aut(F_0)`, so `X` is the set of the orbits of `A`
on `Y`. The orbit of the point of `gamma` has `[A : A ∩ gamma Gamma_0(M) gamma^(-1)]`
elements when counted in `PSL_2(Z)`, and this is the index of the automorphs of
`F = g F_0 o gamma` in `Gamma_0(M)` among all its automorphs. In case (a) this index is
`log N(T_0'(F)) / (2 log eps_d)`, in case (b) it is `(w(d)/2) / (|Aut_M(F)|/2)`. Summing
over the orbits gives `|Y|` times `2 log eps_d` or `2 / w(d)`. QED

For a discriminant `Delta` (not a square) define, with the sums over the `g >= 1` such
that `Delta / g^2` is a discriminant,

    H_M(Delta) = sum_g 2 h+(Delta/g^2) log(eps_(Delta/g^2)) prod_{p | M} rho_p(g, Delta)    (Delta > 0),
    E_M(Delta) = sum_g (2 h(Delta/g^2) / w(Delta/g^2)) prod_{p | M} rho_p(g, Delta)         (Delta < 0),

where `h+(d)` is the number of `SL_2(Z)`-classes of primitive forms of discriminant
`d > 0`, `h(d)` is the number of classes of primitive positive definite forms of
discriminant `d < 0`, and `rho_p(g, Delta)` is the `rho_p` of Lemma 3.4 for
`d = Delta / g^2`.

**Proposition 3.5.** For the group `Gamma_M` and the character of the class
`(eps, delta)`,

    NEl = 2^(-omega(M)-1) sum over Q | M of eps_Q ( Hyp+_Q + (-1)^delta Hyp-_Q ),
    El  = 2^(-omega(M)-1) sum over Q | M of eps_Q Ell_Q,

    Hyp+_Q = sum over s >= 1 with Q s^2 > 4 of H_M(Q^2 s^2 - 4Q) g(u_(Q,1,s)) / sqrt(Q s^2 - 4),
    Hyp-_Q = sum over s >= 1 of H_M(Q^2 s^2 + 4Q) g(u_(Q,-1,s)) / sqrt(Q s^2 + 4)
             + [Q > 1] (1/4) H_M(4Q) g(0),
    Ell_Q  = E_M(-4Q) K_(pi/2) + [Q <= 3] 2 E_M(Q^2 - 4Q) K_(theta_Q),

where `K_t = (1 / (2 sin t)) int_R e^(-2tr) / (1 + e^(-2 pi r)) h(r) dr` and
`theta_1 = pi/3`, `theta_2 = pi/4`, `theta_3 = pi/6`.

*Proof.* By section 3.2 the two terms are `2^(-omega(M)-1)` times sums over the
`Gamma_0(M)`-orbits on the cosets, and by Lemma 3.3 the orbits in the coset of
`(Q, sigma)` with trace `Q s` correspond to the `Gamma_0(M)`-orbits of forms of
discriminant `Delta` with `M | A`, for `s >= 1`. For `s = 0` they correspond to the orbits
of pairs `{F, -F}`.

*Hyperbolic elements and glide reflections (`s >= 1`, `Delta > 0`).* The forms of
discriminant `Delta` fall into the `SL_2(Z)`-orbits of the `g F_0`, with `F_0` running
over representatives of the `h+(Delta/g^2)` classes of primitive forms. Lemma 3.4 (a) and
the formulas for the norm give the terms with `s >= 1`.

*Reflections (`sigma = -1`, `s = 0`, `Q > 1`, `Delta = 4Q`).* Let `F` have discriminant
`4Q` and `M | A`, and let `Z_±` be the image in `PSL_2(Z)` of the `eta` in `Gamma_0(M)`
with `F o eta = ± F`. If `-F` is in the orbit of `F`, the pair `{F, -F}` is one orbit
of forms and `Z_±` contains the automorphs with index 2, so by Lemma 3.1
`vol(Z_±) = log N(T_0'(F)) / 2`. Otherwise the pair consists of two orbits of forms with
the same `log N(T_0')`, and `vol(Z_±) = log N(T_0'(F))`. In both cases the sum over the
orbits of pairs of `vol(Z_±)` is half the sum over the orbits of forms of
`log N(T_0')`, that is `H_M(4Q) / 2`. The kernel is `g(0)/2`.

*Elliptic elements (`sigma = 1`, `Q s^2 < 4`).* `cos theta(T) = s sqrt(Q) / 2`, so
`theta = pi/2` for `s = 0` and `theta = theta_Q` for `s = 1`, `Q <= 3`. For `s = 1` the
orbits correspond to the orbits of forms of discriminant `Q^2 - 4Q < 0`, positive and
negative definite; by Lemma 3.4 (b), applied to both kinds, the sum of
`1 / |Z(T) ∩ Gamma_0(M)|` is `2 E_M(Q^2 - 4Q)`. For `s = 0` the orbits correspond to
pairs `{F, -F}` with `F` positive definite, the centraliser is the group of automorphs,
and the sum is `E_M(-4Q)`. QED

### 3.4 The cusp term

`Gamma_M^+ = Gamma_0^*(M)` has one cusp, because the `W_Q` permute the cusps of
`Gamma_0(M)` transitively. Take `eta_1 = infinity`, `N_1 = 1`, `T_1 = [[1, -1], [0, 1]]`.
The stabiliser of infinity in `Gamma_0^*(M)` is generated by `T_1` (a matrix `W_Q` with
`Q > 1` has a nonzero lower left entry), `chi(T_1) = 1`, and `C = {1}`. With
`V = diag(-1, 1)`: `V` fixes infinity, `k(1) = 1`, and `U_1 = 1`, `x_1 = 0`. So
`T_(1,v) = [[-1, v], [0, 1]]`, the map `z -> -conj z + v`, and
`chi(T_(1,v)) = chi(V) = (-1)^delta`. Its fixed points are infinity and `v/2`.

* `v = 0`: `0 = W_M infinity` with `W_M = [[0, -1], [M, 0]] / sqrt(M)`, so
  `c_(1,0) = sqrt(M)`.
* `v = 1`, `M` odd: `1/2 = gamma W_M infinity` for a `gamma = [[a, b], [Mc, d]]` in
  `Gamma_0(M)` with `b/d = 1/2`; the first column of `gamma W_M` is `sqrt(M) (b, d)` and
  `(b, d) = ±(1, 2)`, so `c_(1,1) = 2 sqrt(M)`.
* `v = 1`, `M` even: `1/2 = W infinity` for `W = [[M/2, b], [M, (M/2) d]] / sqrt(M/2)`
  with `(M/2) d - 2b = 1`, a matrix `W_(M/2)`; so `c_(1,1) = sqrt(2M)`.

The lower left entry does not depend on the choice of `V_2`, because two choices differ
by a power of `T_1` on the right. Put

    L_M = log c_(1,0) + log c_(1,1) = log M + log 2  (M odd),   log M + (log 2)/2  (M even),
    A_1 = (1/2pi) int_R h(r) psi(1 + ir) dr,    A_2 = (1/2pi) int_R h(r) psi(1/2 + ir) dr.

Then Theorem 2.1 gives

    Cu = h(0)/4 + A_2/2 - A_1 + g(0) (L_M/4 - (log 2)/2)       (delta = 0),
    Cu = - A_2/2 - g(0) (L_M/4 + (log 2)/2)                    (delta = 1).

### 3.5 The Eisenstein term

`chi(V^(-1) U_1) = (-1)^delta`. For `delta = 1` the set `R` is empty and `Eis = 0`.

Let `delta = 0`. Let `E(z, s)` be the Eisenstein series of `SL_2(Z)`, with constant term
`y^s + phi_1(s) y^(1-s)`,
`phi_1(s) = sqrt(pi) Gamma(s - 1/2) zeta(2s - 1) / (Gamma(s) zeta(2s))`, and put
`F_eps(z, s) = sum over d | M of eps_d E(dz, s)`. As in the proof of Lemma 1.1, `W_Q`
maps `E(dz, s)` to `E(d'z, s)` with `d' = dQ / gcd(d, Q)^2`, so `F_eps o W_Q = eps_Q
F_eps`; also `F_eps o V = F_eps`. The constant term of `F_eps` at infinity is

    prod_p (1 + eps_p p^s) y^s + phi_1(s) prod_p (1 + eps_p p^(1-s)) y^(1-s).

The Eisenstein series `E_1(z, s)` of `(Gamma_0^*(M), chi)` at infinity has the constant
term `y^s + phi_eps(s) y^(1-s)` there. For `Re s > 1` the difference
`F_eps - prod_p (1 + eps_p p^s) E_1` is an eigenfunction with eigenvalue `s(1-s)` whose
constant term is `O(y^(1-s))`; it is square integrable, so it vanishes, because for
`Re s > 1` the number `s(1-s)` is not in the spectrum `[0, inf)`. Hence

    phi_eps(s) = phi_1(s) prod_{p | M} (p^(1-s) + eps_p) / (p^s + eps_p).

`E_1 o V = E_1`, so `E_1^Gamma = 2 E_1`, `R = {1}`, and `phi = phi_eps`,
`tr Phi(1/2) = phi_eps(1/2) = phi_1(1/2) = -1`.

*The discrete spectrum in (3.1).* Besides the cusp forms, the discrete spectrum consists
of the residues of `E_1^Gamma` at the poles of `phi_eps` in `(1/2, 1]`. For `delta = 1`
there is no Eisenstein series. For `delta = 0`, `phi_1` has its only pole in `(1/2, 1]`
at `s = 1`, the denominators `p^s + eps_p` do not vanish for `Re s > 0`, and the factor
`(p^(1-s) + eps_p) / (p^s + eps_p)` vanishes at `s = 1` when `eps_p = -1`. So there is a
residue only when all `eps_p = 1`, namely the constant function. This is the last term
of (3.1).

*The integral.* With the completed zeta function, `phi_1(s) = Lambda(2 - 2s) /
Lambda(2s)`, so

    (phi_1'/phi_1)(1/2 + ir) = 2 log pi - psi(1/2 + ir) - psi(1/2 - ir)
                               - 2 (zeta'/zeta)(1 + 2ir) - 2 (zeta'/zeta)(1 - 2ir).

The poles of the last two terms at `r = 0` cancel. As `h` is even,

    (1/4pi) int h (phi_1'/phi_1)(1/2 + ir) dr = g(0) log pi - A_2 - (1/pi) PV int h(r) (zeta'/zeta)(1 + 2ir) dr.

The function `h(r) (zeta'/zeta)(1 + 2ir)` has a simple pole at `r = 0` with residue
`i h(0)/2`. The principal value is the integral along `Im r = -c` (`0 < c < 1/2`) minus
`pi i` times the residue. On `Im r = -c` the Dirichlet series
`(zeta'/zeta)(1 + 2ir) = - sum_n Lambda(n) n^(-1) e^(-2ir log n)` converges absolutely,
and `int h(r) e^(-iru) dr = 2 pi g(u)`. So

    PV int h(r) (zeta'/zeta)(1 + 2ir) dr = - 2 pi sum_n (Lambda(n)/n) g(2 log n) + pi h(0)/2.

For the local factors, at `s = 1/2 + ir`

    d/ds log( (p^(1-s) + eps_p) / (p^s + eps_p) )
        = - log p ( 2 + sum_{k >= 1} (-eps_p)^k p^(-k/2) (p^(ikr) + p^(-ikr)) ),

and its integral against `h / (4 pi)` is
`- log p ( g(0) + sum_{k >= 1} (-eps_p)^k p^(-k/2) g(k log p) )`. Altogether, for
`delta = 0`,

    Eis = - h(0)/4 - A_2 + g(0) (log pi - log M) + 2 sum_n (Lambda(n)/n) g(2 log n)
          - sum_{p | M} log p sum_{k >= 1} (-eps_p)^k p^(-k/2) g(k log p).

### 3.6 The class trace formula

Put `I_0 = int_R h(r) r tanh(pi r) dr` and

    Par_(M,eps,0) = - A_2/2 - A_1 + g(0) (L_M/4 - (log 2)/2 + log pi - log M)
                    + 2 sum_n (Lambda(n)/n) g(2 log n)
                    - sum_{p | M} log p sum_{k >= 1} (-eps_p)^k p^(-k/2) g(k log p),
    Par_(M,eps,1) = - A_2/2 - g(0) (L_M/4 + (log 2)/2).

`Par_(M,eps,delta)` is `Cu + Eis`; the terms with `h(0)` cancel.

**Theorem 3.6.** For squarefree `M`, a class `(eps, delta)` of level `M` and a pair
`(g, h)` of trace class,

    S_cusp(M, eps, delta) = prod_{p | M} (p + 1) / (24 * 2^omega(M)) * I_0
        + 2^(-omega(M)-1) sum over Q | M of eps_Q ( Hyp+_Q + Ell_Q + (-1)^delta Hyp-_Q )
        + Par_(M,eps,delta) - [eps = 1 and delta = 0] h(i/2),

with `Hyp±_Q` and `Ell_Q` as in Proposition 3.5 (they depend on `M` through `H_M`,
`E_M`).

**Theorem 3.7 (trace formula for the newforms of a class).** For squarefree `N`, a class
`(eps, delta)` of level `N` and a pair `(g, h)` of trace class,

    S_new(N, eps, delta) = prod_{p | N} (p - 1) / (24 * 2^omega(N)) * I_0
        + sum over Q | N of (eps_Q / 2^(omega(Q)+1)) ( Hyp+_Q^new + Ell_Q^new + (-1)^delta Hyp-_Q^new )
        + sum over M | N of mu(N/M) ( Par_(M,eps|M,delta) - [eps|M = 1 and delta = 0] h(i/2) ),

where `Hyp±_Q^new` and `Ell_Q^new` are defined as `Hyp±_Q` and `Ell_Q`, with `H_M`,
`E_M` replaced by

    H^new(Delta) = sum_g 2 h+(Delta/g^2) log(eps_(Delta/g^2)) prod_{p | Q} rho_p prod_{p | N/Q} (rho_p/2 - 1),
    E^new(Delta) = sum_g (2 h(Delta/g^2) / w(Delta/g^2)) prod_{p | Q} rho_p prod_{p | N/Q} (rho_p/2 - 1).

*Proof.* Insert Theorem 3.6 into (1.2). The coset of `Q` occurs at the levels `M` with
`Q | M | N`, with the factor
`2^(-omega(M)-1) prod_{p | M} rho_p = 2^(-omega(Q)-1) prod_{p | Q} rho_p prod_{p | M/Q} (rho_p/2)`,
and `sum over M of mu(N/M) prod_{p | M/Q} (rho_p/2) = prod_{p | N/Q} (rho_p/2 - 1)`. The
same computation with `rho_p` replaced by `p + 1` gives the identity term. QED

If `(Delta/p) = 1` for a prime `p | N/Q`, then `p` divides no `g`, `rho_p = 2` for every
`g`, and the term of `Delta` vanishes. The scripts skip these discriminants.

## 4. From `h` to `g`

All functionals are expressed through `g`. Let `g` be even, twice continuously
differentiable, with compact support. (The test functions of section 5 are cubic
splines.)

**(4.1)** `h(i/2) = 2 int_0^inf g(u) cosh(u/2) du`.

**(4.2)** `I_0 = - 2 int_0^inf g'(u) / sinh(u/2) du`.

*Proof.* `1/sinh(u/2) = 2 sum_{k >= 0} e^(-(k+1/2)u)` for `u > 0`, the partial sums are
bounded by `1/sinh(u/2)`, and `g'(u) = O(u)` at 0, so the series may be integrated term by
term. For `a > 0`, integration by parts and
`int_0^inf g(u) e^(-au) du = (1/2pi) int h(r) a / (a^2 + r^2) dr` give
`int_0^inf g'(u) e^(-au) du = - (1/2pi) int h(r) r^2 / (a^2 + r^2) dr`. The sum over
`a = k + 1/2` of `2r / (a^2 + r^2)` is `pi tanh(pi r)`. The sum over `a` and the integral
over `r` may be exchanged: `g''` is square integrable, so `r^2 h(r)` is square integrable
by Plancherel's theorem, hence `r h(r)` is integrable by the Cauchy-Schwarz inequality,
and `sum_a r^2 / (a^2 + r^2) <= pi |r| / 2`. QED

**(4.3)** `A_1 = - gamma g(0) - int_0^inf (g(u) - g(0)) / (e^u - 1) du` and
`A_2 = - (gamma + 2 log 2) g(0) - int_0^inf (g(u) - g(0)) / (2 sinh(u/2)) du`, with
Euler's constant `gamma`.

*Proof.* `psi(z) = - gamma + int_0^inf (e^(-u) - e^(-zu)) / (1 - e^(-u)) du` for
`Re z > 0`, `psi(1/2) = - gamma - 2 log 2`, and `(1/2pi) int h(r) e^(-iru) dr = g(u)`. QED

If `g` vanishes beyond `U`, the parts of the integrals beyond `U` are
`g(0) log(1 - e^(-U))` and `g(0) log tanh(U/4)`.

**(4.4)** For `0 < t < pi`, `K_t = (1/2) int_0^inf g(u) cosh(u/2) / (sinh^2(u/2) + sin^2 t) du`.

*Proof.* `int_R e^(-2tr + iru) / (1 + e^(-2 pi r)) dr = 1 / (2 sin(t - iu/2))`, from
`int_R e^(ax) / (1 + e^x) dx = pi / sin(pi a)` for `0 < Re a < 1`. Pairing `u` with `-u`
and using `sin(t - iu/2) sin(t + iu/2) = sinh^2(u/2) + sin^2 t` gives the claim. QED

The script `check_transform_identities.py` compares both sides of (4.1) to (4.4)
numerically for three test functions.

## 5. The certificate

Let `delta_0 = 1/4` (the knot spacing; it is called `delta` in the scripts) and let
`hat` be the piecewise linear function with `hat(0) = 1` supported on
`[-delta_0, delta_0]`. For rational numbers `x_0, ..., x_(m-1)` put

    f(u) = sum_j x_j (hat(u - j delta_0) + hat(u + j delta_0)) / 2,     g = f * f.

Then `g` is an even cubic spline supported in `[-2 m delta_0, 2 m delta_0]`, and

    h(r) = F(r)^2,   F(r) = int f(u) e^(iru) du = delta_0 (sin(delta_0 r/2) / (delta_0 r/2))^2 sum_j x_j cos(j delta_0 r).

`F` is real on the real axis and on the imaginary axis, `h(r) = O(r^(-4))` in every
strip, so `(g, h)` is of trace class and `h >= 0` at every spectral parameter. With
`B(u) = delta_0 beta(u / delta_0)`, `beta = hat_1 * hat_1` the cubic B-spline with knots
`-2, ..., 2`, and `B_n(u) = (B(u - n delta_0) + B(u + n delta_0)) / 2`,

    g = sum_{j,k} x_j x_k (B_(j+k) + B_|j-k|) / 2.

**Proposition 5.1.** Let `S` be `S_new(N, eps, delta)`. If
`S[g] < min over 0 <= t <= 1/2 of F(it)^2`, then the class `(eps, delta)` of level `N`
contains no exceptional newform.

*Proof.* An exceptional newform has `r_f = i t` with `0 < t < 1/2` and contributes
`F(it)^2` to `S[g]`; all other terms of `S[g]` are nonnegative. QED

The same argument shows that the number of exceptional newforms of the class, counted
with multiplicity, is at most `S[g] / min over 0 <= t <= 1/2 of F(it)^2` whenever this
minimum is positive. The scripts call an upper bound for this quotient the *bound* of
the class.

*The lower bound for `F(it)`.* `F(it) = int f(u) cosh(tu) du = sum_n c_n t^(2n)` with

    c_n = delta_0^(2n+1) / (2n+2)! * sum_j x_j ( (j+1)^(2n+2) - 2 j^(2n+2) + (j-1)^(2n+2) ),

and `|c_n| 4^(-n) <= delta_0 sum_j |x_j| * (m delta_0 / 2)^(2n) / (2n)!`, because `f` is
supported in `[-m delta_0, m delta_0]` and the integral of
`|hat(u - j delta_0) + hat(u + j delta_0)| / 2` is `delta_0`. The script truncates the
series at an index from which these bounds decrease at least geometrically with ratio
1/2, and subtracts twice the first omitted bound. For the truncated polynomial `P(s)`,
`s = t^2` in `[0, 1/4]`, it first tries to certify `(P(s) - P(0)) / s >= 0` on `[0, 1/4]`
by bisection with a Lipschitz bound, in which case `P >= P(0) = c_0`; otherwise it uses
the least value of `P` on a grid minus a Lipschitz term.

*The choice of `x`* is heuristic (floating point): `x` minimises the quadratic form
`S[f * f]` under `F(0) = 1`. Its entries are then treated as exact rational numbers, and
`S[g]` and the lower bound are evaluated rigorously for them.

*The audit.* The script also evaluates `S[f * f]` rigorously for a second `f`, the least
pivot direction of an `LDL^T` factorisation of the matrix of the quadratic form, and
requires an enclosure that lies above zero. This is not needed for Proposition 5.1. It is
a test of the input data: `S[f * f] >= 0` for every `f`, so an enclosure that lies below
zero would show an error in the formula or in the arithmetic. The script asks for more
and refuses the certificate unless the enclosure lies above zero. This rule can refuse
correct data, and it cannot accept wrong data that the main inequality refuses.
`verify_negative_controls.py` shows that the audit detects wrong class number weights at
small discriminants, missing elliptic terms and wrong local factors, also in classes
where the main inequality still holds. The audit does not detect every error: in the same
script a doubled weight at the discriminants 285 or 357, whose terms lie in the last
knots of the support of the test functions used there, changes the class traces of level
1 and passes all three conditions. So the correctness of the class number weights rests
on the computation of section 6 and not on the audit. `verify_arithmetic_core.py`
compares the lists of reduced forms with a direct search for all discriminants below
2500 and four larger ones, and the weights with Dirichlet's class number formula for all
discriminants below 1200.

## 6. Rigorous evaluation

Real numbers are enclosed in intervals with endpoints `k / 2^160`, `k` an integer
(`ball.py`). Every operation rounds the lower endpoint down and the upper endpoint up.

*Elementary functions.* `log` writes its argument as `2^e m` with `1 <= m < 2` and uses
`log m = 2 atanh((m-1)/(m+1))` with the series of `atanh z`, `0 <= z <= 1/2`, whose
remainder after the term `z^j / j` is at most `(4/3) z^(j+2) / (j+2)`. `exp` halves its
argument until `|r| <= 2^(-8)`, sums the Taylor series until a term is below `4 * 2^(-160)`
(the remainder is then at most twice the last term), and squares back. `pi` comes from
Machin's formula with the alternating series of `atan`. Euler's constant comes from
`gamma = H_n - log n - 1/(2n) + sum_{j <= J} B_(2j) / (2j n^(2j)) + R`,
`|R| <= |B_(2J+2)| / ((2J+2) n^(2J+2))`, with `n = 256`, `J = 12`.

*Values of the splines.* `B_n` is an exact rational cubic polynomial between knots. At an
interval `u` that contains a knot both pieces are evaluated and the hull is taken.

*Functionals with a smooth kernel away from 0* (`I_0`, `A_1`, `A_2`, `K_t`). On
`[k delta_0, (k+1) delta_0]`, `k >= 1`, the script uses the expansions in `q = e^(-u/2)`

    1/sinh(u/2) = 2 sum_{j odd} q^j,     1/(e^u - 1) = sum_{j even, j >= 2} q^j,
    cosh(u/2) / (sinh^2(u/2) + s2) = 2 sum_{n >= 0} (U_n(c) + U_(n-1)(c)) q^(2n+1),   c = 1 - 2 s2,

with the Chebyshev polynomials `U_n` of the second kind (the last expansion is
`2q(1 + q^2) / (1 - 2c q^2 + q^4)`). For `s2 = 1, 3/4, 1/2, 1/4` the coefficients
`U_n(c) + U_(n-1)(c)` are bounded by 2 in absolute value. The integrals
`int_u^inf t^i e^(-jt/2) dt`, `i <= 3`, are `e^(-ju/2)` times explicit polynomials in `u`
and `2/j`. The series is cut when `q^j < 2^(-140)`; the omitted terms `j' >= j >= 2` have
coefficients at most 4 in absolute value and integrals at most
`e^(-j'u/2) (u^3 + 3u^2 + 6u + 6)` (and the analogous polynomials for `i < 3`), so their
sum is at most `4 P_i(u) q^j / (1 - q)`.

*Functionals on `[0, delta_0]`.* The kernels `u / sinh(u/2)`, `u / (e^u - 1)` and
`cosh(u/2) / (sinh^2(u/2) + s2)` are replaced by Taylor polynomials with exact rational
coefficients. The remainder on `[0, delta_0]` is at most
`B (delta_0 / rho)^(n+1) / (1 - delta_0 / rho)` when the kernel is analytic and bounded by
`B` on `|u| <= rho`:

* `u / sinh(u/2)`: `rho = 3`, `B = 16/5`, since `|z / sinh z| <= pi/2` for `|z| <= pi/2`
  (on `|z| = pi/2`, `|sinh z|^2 = sinh^2 x + sin^2 y >= x^2 + sin^2 y >= 1`);
* `u / (e^u - 1) = e^(-u/2) (u/2) / sinh(u/2)`: `rho = 3`, `B = 36/5 >= e^(3/2) pi / 2`;
* the elliptic kernels: `rho = 3/4`, `B = cosh(3/8) / (1/4 - sinh^2(3/8))`, since
  `s2 >= 1/4`.

*Class numbers.* The weights `h+(d) log eps_d` are computed from reduced forms. A form
`(a, b, c)` of discriminant `D > 0` is reduced when `|sqrt(D) - 2|a|| < b < sqrt(D)`. By
the classical theory of cycles of reduced forms, the reduced forms of a class form one
cycle, and the product of `(sqrt(D) + b) / (sqrt(D) - b)` over the cycle is `eps_d^2`
(`d` the discriminant of the primitive form). The map `(a, b, c) -> (-a, b, -c)` is a
bijection between the reduced forms with `a > 0` and those with `a < 0` that preserves
`b`. Hence

    sum over the reduced forms (a, b, c) of discriminant D with a > 0 and content g
        of log( (sqrt(D) + b) / (sqrt(D) - b) )  =  h+(D/g^2) log eps_(D/g^2).

`reduced_forms.py` lists the reduced forms with `0 < a <= |c|` from the factorisations of
`a <= sqrt(D)/2` and square roots of `D` modulo `4a`; a form with `a < |c|` stands also
for `(|c|, b, -a)`. The products of `sqrt(D) + b` and of `sqrt(D) - b` are accumulated
with `sqrt(D)` rounded down at 128 fractional bits and the running products truncated to
192 bits. Each factor loses at most the relative amount `2^(-128) + 2^(-191)` in the
numerator and `sqrt(D) 2^(-129) + 2^(-191)` in the denominator (because
`sqrt(D) - b >= 2 / sqrt(D)`), and the logarithm of the quotient is widened by twice the
number of factors times the larger of the two. `verify_arithmetic_core.py` compares the
result with Dirichlet's class number formula, which is an independent route to the same
numbers.

For negative discriminants, `h(d)` is the number of reduced positive definite forms.

*Sums over conjugacy classes.* For each `Q` the script lists `s = 1, 2, ...` until the
enclosure of `u_(Q,1,s)` lies beyond the support of the basis; `u_(Q,-1,s) > u_(Q,1,s)`,
so all later terms vanish. The sums over prime powers end in the same way.

## 7. What is taken from the literature

* Theorem 2.1, from [BS07] as restated in [BLS]. It was read in [BLS] in this work.
* The decomposition (1.1), cited from [BS07], section 2.3.
* Used without a source read in this work, as standard facts: the area of
  `Gamma_0(M) \ H`; the transitivity of the Atkin-Lehner involutions on the cusps of
  `Gamma_0(M)` for squarefree `M`; the constant term and functional equation of the
  Eisenstein series of `SL_2(Z)`; the description of the discrete spectrum (cusp forms
  and residues of Eisenstein series); the integral formula for `psi`; the partial
  fractions of `tanh`; the cycle theory of reduced indefinite forms; the
  Euler-Maclaurin expansion of the harmonic numbers; Machin's formula.

The formula of Theorem 3.7 is tested against independent data in
`check_known_maass_forms.py`: the lowest Maass forms of levels 1, 2 and 6 in the LMFDB
are seen by the class traces in exactly one class, which has the parity and the product
of Atkin-Lehner signs that the LMFDB lists for them. The single signs at level 6 are
tested through the oldforms that come from the forms of level 2.

[BS07] A. R. Booker and A. Strömbergsson, Numerical computations with the trace formula
and the Selberg eigenvalue conjecture, J. reine angew. Math. 607 (2007), 113-161.

[BLS] A. R. Booker, M. Lee and A. Strömbergsson, Twist-minimal trace formulas and the
Selberg eigenvalue conjecture, J. London Math. Soc. (2) 102 (2020), 1067-1134,
arXiv:1803.06016.
