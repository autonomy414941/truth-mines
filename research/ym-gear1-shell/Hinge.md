# The square-root test LXXIII. The sharp finite-change coefficient of a square and uniform strict minimization on two faces, even across a fold

On the complete unit lattice \(\mathbb Z^4\), let U be any stationary Wilson SU(2) field with \(S=\sum s_p\le 12\pi^2/11\), where \(s_p=1-\operatorname{Re}P_p\), Re is half trace, and geometric plaquettes are counted once. Write \(D_e=\sum_{p\ni e}s_p\). Then
\[
                 \boxed{s_{\max}<43/50,\qquad D_{\max}<129/50.}               \tag{1}
\]
For **any** two plaquettes sharing an edge let I consist of the seven links of their union. For any V agreeing with U off I we get
\[
       \boxed{S(V)-S(U)\ \ge\ \tfrac1{100}\sum_{e\in I}|V_e-U_e|^2.}           \tag{2}
\]
In particular there is at most one solution under the action bound for the fixed exterior. There is no stability assumption, no restriction on the size of the change and no action restriction on V. These are classical results. They do not prove flatness or the thermal crossover estimate.

## 1. The two caps

Starting with LXXII, use these four additional integer witnesses in order. The lower bounds on patch action are rounded down. The two centers and definition of the shells are as in LXXI, with the mixed cubic identities of LXX.

|data|center and test interval|other cap used|patch depth|diagonal depth|lower bound|
|---|---|---:|---:|---:|---:|
|price275|link [2.75,3]|.95|4|3|10.88979630|
|price090|face [.90,.95]|2.80|4|3|10.81742251|
|price086|face [.86,.90]|2.80|4|4|10.79756669|
|price258|link [2.58,2.75]|.86|4|3|10.78130894|

All four exceed the critical action. The cap used on the two middle rows is weaker than the result of the first row. In particular each plaquette cosine exceeds .14.

## 2. A sharp bound at one square

On a plaquette of the old field write P for its product, \(c=\operatorname{Re}P\), \(A=\operatorname{Im}P\), \(h^2=1-c^2\). For n changed links in cyclic order there are unit quaternions \(L_i\) such that the new real part is \(\operatorname{Re}(P L_1\cdots L_n)\), and changing each link alone gives \(\operatorname{Re}(P L_i)\). Indeed a changed oriented factor is its old value times its relative change, which is then conjugated through the remaining **old** suffix. Thus \(2(1-\operatorname{Re}L_i)=|V_i-U_i|^2\) even for reversed links.

For \(T_0=1,\ T_i=L_1\cdots L_i\) set
\[
 F=\operatorname{Re}P(T_n-1)-\sum_i\operatorname{Re}P(L_i-1)
\]
where Re acts on the whole product. The estimate needed is \(F\le\sum_i K_i(1-\operatorname{Re}L_i)\). It suffices to test a tridiagonal matrix. In fact \(L_i=\bar T_{i-1}T_i\), so for \(w_i=T_i-1,\ k_i=K_i-c\) we have
\[
  2\sum K_i(1-\operatorname{Re}L_i)-2F
  =c|w_n|^2+\sum_{i=1}^n
      \left[k_i|w_i-w_{i-1}|^2+2\operatorname{Re}(A\bar w_{i-1}w_i)\right].       \tag{3}
\]
This follows by expanding the imaginary part and telescoping the terms linear in w. The last term has the displayed positive sign. The diagonal blocks of (3) are scalars \(k_i+k_{i+1}\) with \(k_{n+1}=c\). Each off-diagonal block for \(i-1,i\) is a scalar times an orthogonal map, with squared scalar \(k_i^2+h^2\), by quaternion norm multiplication. Successive orthogonal changes of frame reduce this to four identical real chains. The leading minors are \(M_0=1,\ M_1=k_1+k_2\) for \(n\ge2\), then
\[
 M_i=(k_i+k_{i+1})M_{i-1}-(k_i^2+h^2)M_{i-2}\qquad(2\le i\le n).
\]

For four positions with a common coefficient the **optimal** value is
\[
                         K=1+\sqrt{2(1-c)}=1+|1-P| .                          \tag{4}
\]
Indeed for \(y>K\) write \(k=y-c>h\). The first three minors are \(2k,3k^2-h^2,4k(k^2-h^2)\). The last factors as
\((y^2+2y-1-2c)((y-1)^2-2(1-c))\), which is positive. Pass to the limit. For sharpness write \(P=e^{i\theta}\) in any containing complex line, \(0\le\theta<\pi\), and set all \(L_i=e^{i(\pi-\theta)/2}\). The final real part is c and equality holds, with nonzero change. For \(\theta=\pi\) take equal angles tending to zero and use the quotient limit 3.

## 3. Two faces

For the two main squares use the unequal prices, in cyclic order from the common edge,
\[
                       (K_1,K_2,K_3,K_4)=(1.7,2.4,3.4,2.4).
\]
For \(x=1-c\) the first three minors have strictly positive coefficients in x. The fourth is
\[
                     (17591-14750 x-5000 x^2)/1250 \ \ge\ 604/625
                        \quad (0\le x\le .86).
\]
Every other square has at most one link in I except that in the perpendicular case there are two squares with two links in I. Indeed, at each end of the common edge the two outgoing side links can form a corner exactly in the perpendicular case. The two far, parallel links are two lattice steps apart. There are no additional parallel unit-separated pairs outside the main squares. The two-link squares cost 1 on each of their two links by Cauchy on \((L_1-1)(L_2-1)\). One-link squares cost zero. Thus the sum of the assigned prices at any link is at most 3.4, including the two prices 1.7 at the common edge.

The sum of all individual changes is exactly \(\sum_e(6-D_e)(1-\operatorname{Re}L_e)\) by the force equation, since the six oriented staples sum to \((6-D_e)U_e\). The real part of a relative change is independent of which square is used. The correction to the sum of individual changes is \(-\sum_p F_p\). Subtract the prices. The remaining coefficient is at least \(6-2.58-3.4=.02\), proving (2). In particular this handles the folded geometry where a count of shared plaquettes alone loses the bound.

## 4. Reproduction

Run `python3 -E -B -O -W error hinge.py` in `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` at the revision containing `Hinge.md`. The standard-library verifier replays the full chain. Use the argument `tail` to check just the four extra witnesses and (3)'s minors and incidence counts, or `algebra` to check just the latter. Data are compressed JSON integers as in LXX. Every remaining coefficient after subtraction of the sums of squares and linear forms is charged at the adverse endpoint. No numerical SDP result is used as proof.
