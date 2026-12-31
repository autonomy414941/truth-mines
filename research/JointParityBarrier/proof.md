# A bound on the simultaneous low-energy weight of joint tests

Write $N=2^n$, $m_{st}=(-1)^{s\cdot t}$ and $\mathcal Y=\{(s,t):m_{st}=1\}$. Inputs range over all ordered pairs of binary $n$-tuples. A uniform sum divided by $N^2$ includes **both** kinds of inputs. In particular $|\mathcal Y|=N(N+1)/2$.

## The hypothesis on the checks

Use a common complex Hilbert space. For every pair take a positive contraction
\[
                  H_{st}=\sum_{i\in I} L_i(s)R_i(t).
\]
The individual factors may be non-Hermitian. A presentation of cost $c\ge0$ and support $k$ has, for every $s,t,x,y$,
\[
 \sum_i\|L_i(s)^*x\|^2\le c\|x\|^2,\qquad
 \sum_i\|R_i(t)y\|^2\le c\|y\|^2.
\]
Take sets $S_i(s),T_i(t)$ of size at most $k$ in any common finite set. Require
\[
 R_i(t)L_h(s)=(-1)^{|S_h(s)\cap T_i(t)|}L_h(s)R_i(t)
\]
for **all** factor indices. No relation is required among left factors, or among right factors. Products with no shared supports can be assigned empty sets. We assume the whole output has a presentation, including the weights of the consistency checks. Both $I$ and the address set can grow arbitrarily.

## Finite theorem

Suppose $H_{st}\succeq bI$ on every odd input and $0\le a\le b\le1$. Put $\delta=b-a$ and define
\[
 B_0=c+2,\quad B_{j+1}=2\cdot3^{2^j k}B_j^2+1,\qquad
 A_0=1+\delta,\quad A_{j+1}=2A_j^2-1 .
\]
For each even input choose an arbitrary projection $F_{st}$ commuting with that particular $H_{st}$. For a common unit vector $u$ write
\[
 M=\sum_{\mathcal Y}\|F_{st}u\|^2,\qquad
 E=\sum_{\mathcal Y}\langle F_{st}u,H_{st} F_{st}u\rangle .
\]
If $E\le aM$, then for every $j\ge0$
\[
 \boxed{\displaystyle (1+A_{j+1})M\le
              (1+B_{j+1}/\sqrt N)\,N^2.} \tag{1}
\]
This holds for $F_{st}=\mathbf1_{[0,a]}(H_{st})$, so it is an operator upper bound on the sum of these spectral projections. It also holds with $M,E$ evaluated in any single density operator if the average cost condition holds. The projections can be chosen after seeing both labels. The proof makes no assumption about how the verifier's low-energy states are prepared.

**Ensemble form.** Take unit vectors $x_i$, $1\le i\le D$, with no orthogonality requirement, and lists $y_{st,h}$ on even inputs. Suppose
\[
 \sum_h\|U y_{st,h}\|^2\le\sum_i\|U x_i\|^2
 \qquad\text{for all bounded linear }U.
\]
This is equivalent in finite dimensions to domination of the two unnormalized covariance matrices. Define $M$ and $E$ by summing squared norms and energies of the $y$ vectors. With $E\le aM$ the right side of (1) becomes $(1+B_{j+1}/\sqrt N)DN^2$.

## 1. A signed average

For any presented operator family $W$ of cost $C$ and any two lists of vectors of norms at most one, let
\[
 \mathcal S(W;x,y)=\sum_{s,t}m_{st}\operatorname{Re}\langle x_s,W_{st}y_t\rangle .
\]
Then $|\mathcal S|\le C N^{3/2}$. Indeed, the two vector arrays $L_i(s)^*x_s,R_i(t)y_t$ have sums of squared norms at most $CN$. Applying the Walsh matrix $(m_{st})$ to the first array multiplies its sum of squared norms by $N$ by orthogonality. Cauchy–Schwarz finishes the estimate. The sign supports are used only to control costs of products.

## 2. Products

For sets $S,T$ in the address alphabet there are real vectors $f_S,g_T$ with
\[
 \langle f_S,g_T\rangle=(-1)^{|S\cap T|},\quad
 \|f_S\|^2=3^{|S|},\quad \|g_T\|^2=3^{|T|}.
\]
Use tensor products of $(1,0,0)$ off the sets, $(1,1,1)$ on $S$ and $(1,-1,-1)$ on $T$. Coordinates outside $S\cup T$ contribute exactly one.

Square a presentation of cost $C$ and support $d$. Distribute the product, crossing $R_i$ past $L_h$. Use the factors
\[
           f_{S_h}(z)L_iL_h,\qquad g_{T_i}(z)R_iR_h
\]
indexed by $i,h,z$. They represent $W_{st}^2$ exactly. Their new sign supports are $S_i\triangle S_h$ and $T_i\triangle T_h$ by the four original swap identities. The row sum is at most
\[
    3^d\sum_{i,h}\|L_h^*L_i^*x\|^2 \le 3^d C^2 \|x\|^2,
\]
and the column sum obeys the same estimate with the two summations reversed. The new support is at most $2d$.

Set
\[
    W_0=(1+b)I-H,\qquad W_{j+1}=2W_j^2-I
\]
pointwise. Two scalar terms of magnitude at most one give the initial cost. Duplicating the square and adding the negative identity gives the recurrence for $B_j$. Thus $W_j$ has cost at most $B_j$ and support at most $2^j k$. This step charges only marked positions, independently of how often other tests access these positions.

## 3. The positive moment

On an odd input, $0\preceq W_0\preceq I$. Each $W_j$ is self-adjoint and remains a contraction there, since $z\mapsto2z^2-1$ maps $[-1,1]$ into itself. The norm identity
\[
 \|(2W^2-I)x\|^2=\|x\|^2+4(\|W^2x\|^2-\|Wx\|^2)
\]
gives the same step without diagonalization. On even inputs $I+W_{j+1}=2W_j^2$ is positive. Apply the signed bound with $x_s=y_t=u$ to obtain
\[
  2\sum_{\mathcal Y}\|W_j(s,t)u\|^2
 \le N^2+\mathcal S(W_{j+1};u,u)
 \le N^2+B_{j+1}N^{3/2}. \tag{2}
\]
Every odd term $1-\langle u,W_{j+1}u\rangle$ dropped in the first inequality is nonnegative. In particular (2) is uniform in the state $u$.

To lower bound the moment using only an **average** completeness guarantee, put $D_0=1$ and $D_{j+1}=4A_jD_j$. For every vector $v$ and every label pair,
\[
 \langle v,W_jv\rangle\ge
 A_j\|v\|^2+D_j(a\|v\|^2-\langle v,Hv\rangle).
\]
The initial identity is exact. Expand $\|W_j v-A_jv\|^2\ge0$ and use $A_j\ge1$ for the induction. In particular $D_j\ge0$. At step $j+1$ add $\|v\|^2$ to both sides. On each even input take $v=F_{st}u$. Commutation gives $\|W_jv\|\le\|W_ju\|$. Sum and use $E\le aM$ to get (1). In the ensemble version take $v=y_{st,h}$, use domination with $U=W_j(s,t)$, and sum (2) over $x_i$. This proof of the moment lower bound also works for mixed states by summing over a spectral decomposition with the same weights throughout.

## 4. Finite consequences

If $c+2\le 2^w$, then
\[
 4B_j\le 2^{\,2^j(w+2+j k)} .
\]
For the induction use $B_j\ge1$ and $4(2\cdot 3^m B^2+1)\le (4B)^2 4^m$. Both $A_j\ge1+4^j\delta$ and $A_j\ge (1+\delta)^{2^j}$ follow directly by induction.

If $n\ge2^{j+2}(w+2+(j+1)k)$ then $B_{j+1}/\sqrt N\le1/4$. Consequently, writing $q=M/N^2$ or $q=M/(DN^2)$,
\[
     q\bigl(1+(1+\delta)^{2^{j+1}}\bigr)\le5/4,\qquad
     q(2+4^{j+1}\delta)\le5/4. \tag{3}
\]
For $q\ge1/8$ and $4^{j+1}\delta>8$ this is impossible. For fixed positive $\delta$ and bounded $c,k$, the largest affordable dyadic degree is $\Omega(n/\log n)$. Thus the conditional average spectral weight on even pairs is at most $\exp[-\Omega(n/\log n)]$. The factor converting $q$ to a conditional average is $2N/(N+1)$. More generally, for any affordable degree $\ell=2^{j+1}$ and $q>0$, (3) implies $\delta\le(5/(4q)-2)/\ell^2$.

## 5. Encoders and information

For the two tagged strings, take the images of the $D=4N$ logical basis vectors as $x_i$. On each even input use the $N$ symmetric ground states, encoded by the same isometry, as $y_{st,h}$. They are sums of disjoint pairs of basis images divided by $\sqrt2$. The inequality $\|u+v\|^2/2\le\|u\|^2+\|v\|^2$ gives domination after applying any $U$. Thus $q=(N+1)/(8N)\ge1/8$. For a channel use a Stinespring isometry and tensor every output operator, including each factor, by the identity on the environment. The swapped signs and cost bounds persist by summing squared norms in an environment basis. A physical NO lower bound persists under this tensor extension as well.

There is a useful alternative reading of (1). Let $\rho_{st}$ be **any** ensemble of physical witnesses, with the label pair uniform on even inputs and average energy at most $a<b$. Put $a'=(a+b)/2$. Measuring the low-energy projection at $a'$ succeeds with probability $p\ge1-a/a'$ by positivity. Against the product of the label distribution and the mean witness, its success probability $r$ is at most
\[
 r_*=\frac{2N}{N+1}\,\frac{1+B_{j+1}/\sqrt N}{1+A_{j+1}(b-a')}.
\]
Here $A_i(x)$ denotes the growth recurrence with initial value $1+x$. Data processing of relative entropy under this binary measurement gives, in bits,
\[
 I(ST:\mathrm{witness})\ge p\log_2(1/r)-h_2(p)
       \ge (1-a/a')\log_2(1/\min(1,r_*))-1.
\]
The binary relative entropy also contains $(1-p)\log_2(1/(1-r))$, which is nonnegative. Thus arbitrary successful states must carry $\Omega(n/\log n)$ bits of information about the labels at bounded cost and fixed promise. A physical register of $m$ qubits carries at most $m$ such bits. The maximally mixed logical ground spaces carry at most two bits since their entropy is $\log_2 D-2$. Even supplying a quantum side register of $d$ qubits with arbitrary correlations adds at most $2d$ by the chain rule and the entropy bounds for a $d$-qubit register. A channel independent of the labels cannot increase this information.

The information consequences use finite-dimensional entropy inequalities. The formal proofs cover the preceding operator, ensemble and resource bounds.
