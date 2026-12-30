# A Boolean circuit with a hard multilinear extension

2026-12-30 · [Arithmetic table lower bound](../sparse-table-screening/README.md) · [Functional lower bound](README.md) · [Tests](check.py)

## 1. A parity-check circuit

Let $q=2^w$, use a binary basis for the alphabet, and take a binary-linear word set $C\subseteq(\mathbb F_2^w)^d$ of dimension $rw$ for $d=2r$. Examples include the half-rate evaluation code and the [layered construction](product-support.md). Put $N=dq$. On N Boolean inputs form

$$
p_i=\bigoplus_a X_{i,a},\qquad
y_i=\bigoplus_a a X_{i,a}.
$$

The output f is one if all $p_i=1$ and $y\in C$, and zero otherwise. These are

$$
H=d+rw
$$

independent affine binary conditions. In each block the linear map to $(p_i,y_i)$ is surjective since its columns $(1,a)$ include $(1,0)$ and the vectors $(1,e_j)$. The output is an indicator of a nonempty affine subspace of codimension H.

Its multiplicative complexity (AND gates with XOR and constants free) is **exactly $k=H-1$**. The upper bound is conjunction. For the lower bound, independent linear coordinates turn f into a product of H literals. Its Boolean algebraic degree is H, since affine changes cannot increase the degree and the inverse is affine too. A circuit with k AND gates has Boolean algebraic degree at most $k+1$. To see this, replace the first AND by a fresh variable, apply induction to the remaining circuit, and substitute the product of two affine forms into the multilinear representative. This increases degree by at most one before reduction of powers.

There is also a full-basis circuit of size $O(N+(dw)^2)$ and depth $O(w+\log(dw))$. Within each block recursively split the alphabet by its leading bit. The parity and all remaining weighted sums are obtained by XOR of the two child answers. The leading-bit sum is the second child's parity. This recurrence uses $O(q)$ binary gates per block since $\sum_{j\ge1}j/2^j<\infty$. Finally compute the linear checks by balanced parity trees and take their conjunction. When $q\ge d w^2$, including the parameter sequences used below, the total is $O(N)$.

On partial one-hot inputs $x^J$ the value is zero unless $J=[d]$. On full words the value is $\mathbf1_C(x)$. Consequently over **every** computation field the unique multilinear polynomial $P_f$ agreeing with f on the Boolean cube has selected coefficient table $\mathbf1_C$. Existence follows by summing the products of literals for accepting assignments and uniqueness by Boolean differences. In characteristic two there is also a formal degree-H polynomial of size $H-1$ with free affine inputs computing f on the cube. It need not be multilinear.

## 2. No subexponential dependence on the AND count

Consider any putative size bound $N^{O(1)}2^{o(k)}$ for producing an arithmetic circuit for the canonical multilinear extension of a Boolean circuit with k AND gates. Even the following weaker output requirement is impossible for a universal bound of this form.

* It may ignore all formal coefficients except the d-block table just described.
* It need only have nonzero coefficients on half of that table's intended support and may have a ratio $R$ of total nonzeros to hits as large as $N^B$ for any prescribed fixed B.
* It may use the projected border model, with free affine inputs, any computation field, and arbitrary intermediate and output degrees.

The obstruction is a size lower bound, so it does not depend on the time, uniformity or strategy of a proposed conversion.

**Proof.** Use the half-rate evaluation code. Suppose the bound is $N^A2^{u(k)}$ with $u(k)=o(k)$. Take d growing through even integers. For each d choose w sufficiently large that $w\ge d^2$ and $u(d+rw-1)\le(d+rw-1)/d$. Then $sR\le N^{A+B}2^{O(w)}=q^{O(1)}$. This contradicts the [projected support theorem](../sparse-table-screening/README.md#precise-statements), which gives $sR\ge q^{(1/2-o(1))\sqrt d}$. This sequence has $k/\log N\to\infty$. It uses only linear-size logarithmic-depth Boolean circuits. Even allowing a low-degree extension of degree $d+o(d)$ just on one-hot inputs would contradict [Theorem 2](README.md#5-only-one-hot-inputs-are-needed) by the same choice of parameters.

A fixed-parameter version gives a quantitative tradeoff. For each fixed $A,B\ge0$ there exist a fixed even d and $c>0$ such that whenever w is sufficiently large the required size is at least $N^A2^{ck}$ for the same approximate output requirement. Indeed use the [finite comparison (7)](../sparse-table-screening/README.md#geometry-and-size) at $t=1$. The mask costs at most $1+2\log_q d$ in the logarithm beyond R. As $w\to\infty$ with d fixed the right side of that comparison tends, using its stated bounds, to at least

$$
\frac{d-\pi/4}{2(d-1)}
-\frac1{8(1-1/\sqrt d)}-\frac{4W_d}d.
$$

This tends to $3/8$ as d grows. Take d large enough that the displayed quantity exceeds $1/4$ and $\sqrt d/4>A+B+3$. Since $\log_q N\to1$ and $k/w\to r$, any sufficiently small positive c now works.

## 3. An upper bound over every field

Conversely an exponential dependence on k suffices in full generality. In topological order write each AND input and the final output as an affine form in the primary bits and previous AND results. There are at most $2k+1$ linear forms in the primary bits in this description. Thus $f(x)=g(Lx)$ for a binary matrix L of rank $\ell\le2k+1$ after passing to a basis of the forms.

Let $v_i$ be its columns. Starting with $D_0(0)=1$ and all other entries zero, compute, over the desired arithmetic field,

$$
D_i(z)=(1-X_i)D_{i-1}(z)+X_iD_{i-1}(z+v_i)
\qquad(z\in\mathbb F_2^\ell).
$$

Every entry is multilinear and on Boolean inputs indicates the current binary syndrome. Sum the final entries for which $g(z)=1$. This yields the canonical polynomial using $O(N2^\ell)$ gates. The index arithmetic is binary even when the circuit field has other characteristic. For an affine subspace indicator use $\ell=H=k+1$ directly.

Thus the general upper and lower statements match in requiring exponential dependence up to unspecified constants at a fixed polynomial prefactor. They do not identify a best exponential base.

## 4. Which route fails

Even a conjunction of independent parity tests can have an extremely costly formal representative. A proof that first extracts this coefficient pattern, then assumes every small Boolean circuit admits an economical extension in the stated models, cannot be valid. For the same reason, a high value of a structural invariant implied solely by this pattern cannot certify superlinear Boolean size. This is an explicit counterexample to that conversion step. It does not rule out methods using other information about a Boolean circuit.
