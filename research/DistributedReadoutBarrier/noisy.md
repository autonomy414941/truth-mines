# Noisy readout forces a low-energy subspace even for noncommuting measurements

## Result

A single honest filtered history can force an entire subspace of small Rayleigh quotients. Neither local satisfiability of the original problem nor a commuting sector is necessary. Suppose that

* the noiseless circuit performs an arbitrary coherent measurement, flips its public report bits independently at rate \(0<\gamma<1\), and encodes the true outcome, residual system and coins into private data,
* the private encoding corrects erasure of each propagation check's inspected private qubits,
* each propagation effect annihilates the honest history for that one execution, with the output tilt used by that effect, and
* the output checks annihilate the subspace with all reports zero.

The precise finite hypotheses are below. If a propagation effect sees \(s\) reports, its inspected labels have nonidentity mass \(T\) relative to identity, and its visible one-to-zero output amplitude ratios are \(a_j\), put
\[
 p_*=\min(\gamma,1-\gamma)^s,\quad
 B=T\prod_{j\text{ visible}}\max(1,|a_j|^2),\qquad x=B/p_*.
\]
There is an isometry \(J\), **the same for every term**, on a space of dimension \(|I|2^c\), such that for every normalized nonnegative average \(H=\sum_t w_t L_t\),
\[
 J^\dagger HJ=e I_{\rm log},\qquad
 0\le e\le\sum_{t\ {\rm prop}} w_t\,\frac{x_t}{1+x_t}.              \tag{9}
\]
Here \(c\) is the total number of public bits and \(I\) indexes a basis for the true trajectory, including the residual witness. Thus at least \(|I|2^c\) eigenvalues of \(H\), counting multiplicity, are at most the right hand side by the min–max principle. A scalar compression does not imply that the subspace is invariant. A sharp bound on the **sum of rejection odds**, proved below, gives (9).

For the architecture of [Bafna, Nguyen and Zhang, v1](https://arxiv.org/abs/2610.04952), the relevant equations are (48), (109)–(110), (114) and (146)–(149). The conclusion is about the ordinary energy problem identified in §2.6. It includes general noncommuting measurements with the protected output of (48). It applies on every instance with this structure, including NO instances of arbitrary input energy. The example below has no common eigenvector for the original measurements.

## Finite model

Choose any complex amplitudes \(\alpha_i\), \(\sum_{i\in I}|\alpha_i|^2=1\), and any public word \(r(i)\in\{0,1\}^c\) for each \(i\). With \(y\) the actual report let
\[
 b_{iy}=\prod_{j=1}^c
 \begin{cases}
 \sqrt{1-\gamma} &y_j=r(i)_j,\\
 \sqrt{\gamma}&y_j\ne r(i)_j .
 \end{cases}
\]
The fault-free output is
\[
 B_0=\sum_{i,y}\alpha_i b_{iy}|y\rangle |C_{iy}\rangle .
\]
The private vectors are orthonormal. On any inspected private system \(R\), every operator \(P_R\), extended by identity, obeys
\[
 \langle C_{iy}|P_R|C_{kw}\rangle=c(P_R)\,{\bf1}_{(i,y)=(k,w)} .
\]
This is the usual erasure condition. It holds for an encoding of the trajectory and the coin word \(y\oplus r(i)\), since retaining the true trajectory makes this reindexing a permutation. Tensoring with any fixed work state is allowed. The isometry in (9) is
\[
                   J|i,y\rangle=|0\rangle_f |0\rangle_{\rm pub}|C_{iy}\rangle.
\]
It writes **zero** publicly even for logical indices carrying nonzero records.

For a propagation effect \(0\le L\le I\) let \(A\) denote the visible label groups, \(S\) the visible public bits, and \(R\) the visible private qubits. Take a full list of unit branch vectors \(B_f\), with the specified \(B_0\), and complex coefficients \(\beta_f\) with \(\beta_0=1\). Write \(D_U|y\rangle=(\prod_{j\in U:y_j=1}a_j)|y\rangle\), using nonzero complex ratios \(a_j\). Require
\[
       L\sum_f\beta_f|f\rangle D_{[c]}B_f=0,\qquad
       T=\sum_{\substack{f\ne0\\\mathrm{supp}(f)\subseteq A}}|\beta_f|^2.
\]
Unseen registers are spectators. One may enlarge \(A,S,R\) provided the erasure condition still holds. A different list of tilts is allowed for each effect. One can instead handle a term vanishing on the whole zero-report subspace by assigning it cost zero.

## Rejection odds

Project the unseen labels onto identity and undo the output filter on the unseen reports. Both operations commute with \(L\). The result lies in \(\ker L\) and has the form \(u+w\), where \(w\) is supported on nonzero labels, \(\|w\|^2\le B\), and
\[
 u=\sum_{i,y} d_{iy}v_{iy},\qquad
 d_{iy}=\alpha_i b_{iy}\prod_{j\in S:y_j=1}a_j,\qquad
 v_{iy}=|0\rangle_f |y\rangle_{\rm pub}|C_{iy}\rangle .
\]
Indeed, after conditioning only labels counted in \(T\) remain, and the squared operator norm of \(D_S\) is the displayed product in \(B\).

Write \(m_{iy}=|d_{iy}|^2\) and \(e_{iy}=\langle v_{iy}|L|v_{iy}\rangle\). Each matrix block between two public records with all flags zero is a private operator supported on \(R\), or zero when unseen records differ. Erasure correction therefore makes **both the norm and the energy diagonal** on these vectors. Now rescale the coefficients by arbitrary reals \(g_{iy}\) and call the result \(u(g)\). Subtracting the kernel vector \(u+w\) leaves the energy unchanged. Using \(L\le I\) gives
\[
 \sum_{i,y} m_{iy}g_{iy}^2e_{iy}
    \le\|u(g)-u-w\|^2
    \le\sum_{i,y}m_{iy}(g_{iy}-1)^2+B .                            \tag{10}
\]
For positive mass an entry \(e_{iy}=1\) is impossible. Sending just its \(g_{iy}\) to infinity makes the difference of the two sums grow without bound. Substitute \(g_{iy}=1/(1-e_{iy})\) on all positive mass entries. This proves
\[
                   \sum_{i,y:m_{iy}>0}m_{iy}\frac{e_{iy}}{1-e_{iy}}
                           \le B.                                 \tag{11}
\]

When \(y|_S=0\), the value of \(e_{iy}\) equals one common scalar \(e_L\) by support and erasure. The same compression calculation, including all off-diagonal entries, gives \(J^\dagger LJ=e_L I_{\rm log}\). The total mass of these entries is at least \(p_*\), by independence for each fixed true trajectory and then averaging over \(|\alpha_i|^2\). In (11) these entries alone cost \(p_* e_L/(1-e_L)\) or more. Solving yields (9). An equivalent direct finite calculation in (10) sets \(g=1+x\) on these entries and \(g=1\) elsewhere.

More generally any visible pattern of tilted mass \(p>0\) costs at most \(B/(B+p)\) in scalar compression at that pattern. The sum in (11) limits how many patterns can carry a large rejection probability simultaneously.

## Application to distributed noisy measurements

Expand \(\alpha_y|\xi_y\rangle\) in Eq. (48) in a basis of the residual system. Here the trajectory index \(i\) comprises their true \(y\) and that basis index. The public word before noise is their repetition of \(y\). Their encoded registers store the trajectory and the independent noise word. This gives exactly the required clean branch, including when the measurements do not commute and the residual states depend on the outcomes. At most one share per tested player per private block and correction of the tested erasures imply scalar compression, as explained in [the first note](readout.md). For a two-player test distance three suffices under that placement. No quantum code of growing relative distance is needed.

For the propagation terms use the actual honest equations satisfied by that term. An unchanged edge term can use the unfiltered equation of (114) for the noisy circuit. A vertex of (146) can use the tilted equation with \(a_j=\sqrt{(1-\eta)/\eta}\). Any implementation satisfying (148) for the whole positive sum also gives the required equations. As in the first note, a literal inverse filter formula must be checked against its tensor incidence before inferring those equations. This distinction matters for transmission bonds. The proof here requires no unspecified cancellation.

For independent grouped coefficients with group odds at most \(\delta^2\), at most \(g\) groups and \(s\) inspected bits per term, put
\[
 K=\frac{\max(1,(1-\eta)/\eta)}{\min(\gamma,1-\gamma)},\qquad
 X=K^s\big((1+\delta^2)^g-1\big).
\]
Then (9) is at most \(X/(1+X)\). If \(g\delta^2\le1\), a sufficient condition to be below a proposed \(0<b<1\) is
\[
                        2g\delta^2 K^s < b/(1-b).
\]
In particular, taking \(g\) to count even **all** groups, it suffices that
\(\log(1/\delta)\) dominate \(\log g+s\log K+\log(1/b)\). In the small-noise regime \(\eta=\Theta(\gamma^{0.3})\), \(\log K=1.3\log(1/\gamma)+O(1)\). In the high-gap regime of Remark 9.5 with \(\gamma\) bounded away from zero and one and \(\eta\) close to \(1/2\), \(\log K=O(1)\). Thus at the stated small-injectivity scales, whenever the displayed finite inequality holds, *even one honest history* rules out spectral soundness \(b\). The inequality specifies which choices of the polynomials in Proposition 8.6 it covers. There is no automatic inference from an unspecified polynomial exponent.

For \(\gamma=0\) the uniform lower bound on record mass vanishes. [The sparse input argument](readout.md) instead chooses an auxiliary input satisfying the inspected rows. The [outgoing port argument](ports.md) relaxes the small fault-mass condition on a different grouping of the Bell filters. None of these conclusions challenges a lower bound on the weight of checks having strictly positive rejection probability.

## Sharpness

The denominator and the cap in (9) can both be necessary. Take \(s=c\ge1\), a single trajectory with true word all ones, \(0<\gamma\le1/2\), a common tilt \(a\ge1\), and one binary flag with coefficients \(1,\delta\). Use orthonormal private codewords \(C_y\) and no inspected private data. The one faulty branch is precisely \(|1^s\rangle |C_{0^s}\rangle\). It is orthogonal to \(B_0\), so the two branches are realizable as a common unitary with a toggled input bit by extending two orthonormal columns.

On the flag and public registers, take the plane with ordered basis \(|0,0^s\rangle,|1,1^s\rangle\). Reject its line perpendicular to
\[
                     \big(\gamma^{s/2},\ \delta a^s\big)
\]
and reject nothing outside the plane. The honest history is killed, since the two terms in this plane share the same hidden word. The zero-report compression is exactly
\[
               e_L=\frac{\delta^2 a^{2s}}{\gamma^s+\delta^2 a^{2s}} .
\]
All other clean records cost zero. Hence (11) and (9) hold with equality for the single propagation term. This is sharpness in the finite history model. No claim is made that this one projector is itself the compiled graph Hamiltonian or that its minimum equals its compression.

## A noncommuting example

Consider
\[
 H_{\rm in}=\tfrac12(|1\rangle\langle1|+|+\rangle\langle+|)
\]
with minimum \((1-1/\sqrt2)/2>1/8\). Measure the two reject projectors coherently in this order on \((3|0\rangle+4|1\rangle)/5\). The four pairs of true outcomes and two computational residual basis vectors give eight trajectory indices, all present, with signed amplitudes. Let \(\gamma=1/5\) for two public reports. Encode the three trajectory bits and two actual report bits in five separate five-qubit distance-three codes. The 32 columns are mutually orthogonal and every two-share private operator compresses to a scalar. Include all auxiliary and uninspected factors as spectators.

At each of two sites let \(z\) be a local share bit of the first private block. The local fault label \(f=0,1,2\) leaves the report unchanged, flips it, or flips it controlled by \(z\), respectively. The coefficients are \(1,\delta,\delta\). Write \(F_f(z)=0,1,z\) in these cases. For each incoming report \(y\) and share \(z\), the three coordinates \(|f,y\oplus F_f(z),z\rangle\) form an orthogonal orbit. Take the propagation term to reject the complement of the line with coordinates
\[
              \left(1,\ \delta a^{1-2y},\ \delta a^{z(1-2y)}\right).
\]
Use the appropriate tilt \(a\) of that site. These are local projectors annihilating the filtered history of every input. Also check each report for rejection, giving the four terms equal weight. Every accepted line of a propagation term has some weight on report one, and the orbits are disjoint. Thus the full ground energy is strictly positive.

For \(\delta=1/16\) and tilts \(2,3\), the entire 32-dimensional subspace has energy \(1997651/104624982\). For \(\delta=1/256\) and tilts \(3,4\) it has energy \(4707374661205/32063240713097386\). The example tests the finite mechanism with a genuinely noncommuting input. The absolute number of inspected output bits, in contrast to the previous sharpness construction, is just one per term.

## Verification

* **Lean.** `Claim.noisy_odds` and `Claim.noisy_subspace` in `Statement/Odds.lean` and `Statement/Noisy.lean` are proved by `odds_verified` and `noisy_verified`. The build and dependency audit at `89dc995751cb33bedafe43a3904f7d6839c56f7e` report only `propext`, `Classical.choice` and `Quot.sound`. The scalar compression is expressed by equality of all quadratic forms on the explicit isometric image. The min–max consequence, application and sharpness are mathematical arguments.
* **Computation.** [Exact noisy checks](noisy_checks.py) verify the original pair of measurements and input lower bound, the stabilizer erasure identities and 16,384 joint compression entries, 768 local history lines at each of three parameter choices, the compression on the full logical space, and 162 sharpness cases. The calculation tensors the private Gram entries and uses no floating point arithmetic.
