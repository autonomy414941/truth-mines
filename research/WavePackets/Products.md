# Product and Taylor estimates for unknown coefficients

Work in one Euclidean chart on nested compact center regions, with fixed positive margins as in [Transform](Transform.md). Constants below may depend on any fixed smooth inputs, orders, margins and packet bound constants, but are independent of $\delta,L$. All fields are smooth and have fixed compact input cutoffs. Equality of physical fields on the region in question suffices by exponential localization. The estimates also apply to fixed analytic coefficients since their transform is $O(E_s)$ for every fixed order on such regions.

Suppose a finite list of scalar factors $a_i$ has
$$
           |Ta_i(x,\xi)|\le C E_{s_i}(x,\xi)
$$
on a neighborhood, with $s_i\ge N=30$. For a multi-index $\beta$ let $M_\beta(a)=T((z-x)^\beta a(z))$, the $x$ in the polynomial being held fixed inside the integral. For derivative multi-indices $J_i$ of sizes $j_i\le2$ put $s_*=\min_i(s_i-j_i)$. Then on the smaller region
$$
 \left|M_\beta\left(\prod_i\partial^{J_i}a_i\right)\right|
                 \le C\lambda^{-|\beta|/2} E_{s_*}.             \tag{1}
$$
We use fixed $\beta$, including $\beta=0$. In particular this controls ordinary moments of a single factor.

## 1. Integration of the packet kernel

Substitute the synthesis formula (2) of [Transform](Transform.md) for each factor, with center $y_i$, frequency $\eta_i$ and $\mu_i=\langle\eta_i\rangle$. Define
$$
  D=\lambda+\sum_i\mu_i,\qquad
  \bar x=\frac{\lambda x+\sum_i\mu_i y_i}{D},\qquad
  d=\xi-\sum_i\eta_i,\qquad
  Q=\lambda|x-\bar x|^2+\sum_i\mu_i|y_i-\bar x|^2 .
$$
The integrated $z$ kernel is bounded by
$$
 C\lambda^{-|\beta|/2}(\lambda/D)^{n/2}
      \prod_i\mu_i^{j_i} \exp[-c(Q+|d|^2/D)].                    \tag{2}
$$
Indeed in the Gaussian product the remaining real square after $Q$ is $D|z-\bar x|^2$. The differentiated polynomial amplitudes, after division by $\prod_i\mu_i^{j_i}$ and multiplication by $\lambda^{|\beta|/2}$, are polynomials with bounded coefficients in $\sqrt D(z-\bar x)$ and the scaled center offsets in $Q$. This follows directly by differentiating the linear synthesis amplitude and the phase and Gaussian. The Fourier transform of each Gaussian moment is a polynomial times a Gaussian in $d/\sqrt D$, giving (2) with a smaller $c$.

Unweighted bounds $C\mu_i^{-s_i}$ hold everywhere for the transforms. We can therefore use donor weights $w(y_i,\eta_i)$ inside their good neighborhoods and zero outside. Denote these usable weights by $w_i$. We claim
$$
        w(x,\xi)-\sum_i w_i
              \le C_\epsilon+\epsilon (Q+|d|^2/D)                \tag{3}
$$
for every fixed $\epsilon>0$.

If $|d|\ge c_1 D$ for any fixed $c_1>0$, or if $|\bar x-x|$ exceeds a fixed small margin, $w(x,\xi)\le C\lambda^\alpha$ proves (3). Otherwise transfer the target weight to $\bar x$ at cost $C\lambda^\alpha|x-\bar x|$ by (3) of [Escape](Escape.md). Donor weights at $\bar x$ can be transferred to the respective $y_i$ at cost $C\mu_i^\alpha|y_i-\bar x|$ for small displacements. For displacements exceeding the good margin, discard the donor weight at cost $C\mu_i^\alpha$. Each of these losses is at most a constant plus an arbitrarily small multiple of its corresponding square in $Q$, since $\alpha\le1/2$ and the number of factors is fixed. All short line segments can be taken in a fixed enlargement of the chart region.

If $\max_i\mu_i\le C_1\lambda$, take $c_1$ small enough that $|d|\le|\xi|/2$ at high frequencies. Subadditivity at $\bar x$ gives
$$
 w(\bar x,\xi)\le\sum_i w(\bar x,\eta_i)+C\lambda^{\alpha-1}|d| .
$$
The last error is paid by the mismatch square in (3). At bounded target frequency the target weight is bounded anyway. If $\max_i\mu_i>C_1\lambda$, the two largest frequencies have sizes at least $c_2\max_i\mu_i$ unless $|d|\ge c_1D$, by the triangle inequality. Here one may take $c_2$ depending only on the number of factors, then $C_1$ large and $c_1$ small. For one factor this case has large mismatch. Both of these large covectors have geometric norm at least that of $\xi$ by uniform norm equivalence and the choice of $C_1$. Thus the sum of their weights at $\bar x$ dominates the target weight there by monotonicity of $F_L$ and $e^{\alpha\,\mathrm{osc}(b)}<2$, even for saturated frequencies. This proves (3) also for almost complete cancellation.

After absorption, the integral in the centers of the remaining Gaussian $e^{-c'Q}$ times $(\lambda/D)^{n/2}$ is exactly a constant times $\prod_i\mu_i^{-n/2}$. In one coordinate the matrix of $Q$ in the offsets $y_i-x$ is $\mathrm{diag}(\mu_i)-(\mu_i\mu_j)_{ij}/D$, with determinant $(\lambda/D)\prod_i\mu_i$. Thus the remaining frequency integral after extracting $\lambda^{-|\beta|/2}e^{-w(x,\xi)}$ is bounded by
$$
       C\int e^{-c'|d|^2/D}\prod_i\mu_i^{-(s_i-j_i)-n/2}\,d\eta_i
                                                                  \tag{4}
$$
with integration over all the frequencies. On $|d|\ge c_1 D$ the exponential gives any required power. On the rest choose a largest donor $\mu_h\asymp R$ dyadically. Then $R\gtrsim\lambda$ and $D\asymp R$. Integrate $\eta_h$ with the mismatch Gaussian for volume $O(R^{n/2})$, paying $O(R^{-(s_h-j_h)})$ in total. All other integrals converge uniformly. Summing the geometric series proves (1). The same proof works with frequency restrictions on any of the synthesized factors. In particular a nonlargest factor restricted to $\mu_i\ge c_3\lambda$ contributes the additional decay $O(\lambda^{-(s_i-j_i)+n/2})$ in place of its bounded integral.

## 2. First order expansion in a principal coefficient

Let $a$ be of order $s=N$ or $N+2$ in the above bounds, and $q$ of order $N+2$. Write $M_i$ for a first moment. At the smaller centers we have, for any two coordinate derivatives,
$$
 T(q\,\partial^2 a)=q(x)T(\partial^2 a)+
           \sum_i \partial_i q(x) M_i(\partial^2 a)
                       +O(E_{s-1}).                              \tag{5}
$$
If $A$ has order $N+2$ and $v$ has order $N$, we also have
$$
                 T(Av)=A(x)Tv+O(E_{N+1/2}).                      \tag{6}
$$
Orders of polynomial coefficients in the fields follow first from (1), using the slightly enlarged regions. No analytic extension of $q$ or $A$ is assumed.

Split the synthesis of $q$ or $A$ into $\mu\le\lambda/4$ and higher frequencies for this target $\lambda$. The high part in the original product gives $O(E_{N+2})$ by (4). Indeed if the coefficient is largest, it has order $N+2$. If the differentiated factor is largest, the high coefficient contributes at least $\lambda^{-(N+2)+n/2}$ besides the bound for the differentiated factor. In the subtracted Taylor polynomial the high values and first derivatives at $x$ are $O(\lambda^{-m})$ for every fixed $m$ by unweighted smooth decay, and multiply controlled moments from (1).

For the low part use Taylor's formula along $x+t(z-x)$, $0\le t\le1$. In (5) the remainder is a bounded integral of terms with two factors $z_i-x_i$ and a second derivative of the low coefficient evaluated along this segment. In (6) there is one factor and one derivative. We verify the same product estimate with this evaluation, since applying (1) directly to a variable rescaling would require uniformity at $t=0$.

The low synthesis factor now has frequency $t\eta$ in $z$, Gaussian $\mu|x+t(z-x)-y|^2$, and costs at most $C\mu^j$ times a polynomial in the scaled offset for derivative order $j=1,2$. Since $\mu\le\lambda/4$, uniformly in $t$,
$$
  \lambda|z-x|^2+\mu|x+t(z-x)-y|^2
          \asymp\lambda|z-x|^2+\mu|y-x|^2 .
$$
With operated factor frequency $\eta'$ and center $y'$ the new precision is $D_t=\lambda+t^2\mu+\mu'\asymp\lambda+\mu'$ and the mismatch is $d_t=\xi-t\eta-\eta'$. The minimum of the three real squares controls
$$
       \mu|y-x|^2+\frac{\lambda\mu'}{\lambda+\mu'}|y'-x|^2 .
$$
Completing the square as in (2) still gives the gain $\lambda^{-|\beta|/2}$ for the explicit outside moments and a mismatch Gaussian $e^{-c|d_t|^2/D_t}$. The displayed minimum with $(\lambda/D_t)^{n/2}$ integrates in centers to a bound $C\mu^{-n/2}(\mu')^{-n/2}$. For small relative mismatch at high target frequency we necessarily have $\mu'\asymp\lambda$, since $|t\eta|\le\lambda/4$. Use subadditivity at $x$ with $w(x,t\eta)\le w(x,\eta)$ and transfer the weights from $x$ to $y,y'$ with the two displayed squares. Large relative mismatch again pays any power. The $\eta'$ integral with the mismatch Gaussian costs $O(\lambda^{n/2})$ at comparable frequencies, and the low $\eta$ integral with $\mu^{-(N+2)+j-n/2}$ converges uniformly. Thus the differentiated field costs $\lambda^2 E_s$ in (5) and $E_N$ in (6), and the extra moments pay $\lambda^{-1}$ and $\lambda^{-1/2}$ respectively. This proves both expansions.
