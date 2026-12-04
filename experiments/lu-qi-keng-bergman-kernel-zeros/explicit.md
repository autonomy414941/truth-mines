# A specified rational parameter

The estimates below allow any $0<e\le 2^{-256}$ in the theorem. In particular, $D_{2^{-256}}$ is one bounded convex domain with an interior Bergman kernel zero. All quantities use the weighted disk normalization of the proof.

On $|v|\le3/4$, the rational formula gives $|G(v)|<2^{13}$ and $|G'(v)|<2^{17}$. The modulus of the product of two kernel factors is at most $2^{26}$. Its derivative with respect to an angle, or the common real dilation $x\in[0,1]$, has modulus at most $2^{31}$.

Let $L_e=\int 2fhF\,dA/(2\pi)$, with $F$ as in the proof. Then
$$
 |k_e(1-e^2,-1+e^2)-L_e|\le 2^{34}e^2.
$$
Indeed the original kernel term is at most $24e^2$. The $h^2$ integral has modulus at most $2^{26}e^2$ because $h\le e$. Replacing $x$ by 1 costs at most $2^{32}e^3$ using the derivative bound. For each operator remainder vector the norm is at most $2^{14}e$, by contraction of the orthogonal projection and the bound $m\le2e$ on its support. Since $2ae<1/2$ in the indicated parameter range, the resolvent has norm at most 2. Each of the disk measures $dA/(2\pi)$ and $f^2dA/(2\pi)$ has mass at most one.

Compare $L_e/e^{3/2}$ to its angular limit $L=-722094183/781250000$. Write $d=2^{-32}$ and $U=2^{18}$. For $r<d$, in each of the two half-circles both the scaled cap and the limiting parabola have height at most one and support of length at most $2\pi/\sqrt r$ in $u$. The contribution of this part to the absolute difference is at most $16\cdot2^{26}d^{3/2}=2^{-18}$.

For $r\ge d$ both supports lie in $[-U,U]$ because $\pi/\sqrt d<U$, and $\sqrt e\,U<1$. Write $H_e=h/e$ in the rescaled angular coordinates, and $H_0=[a-r-ru^2/2]_+$. On this interval,
$$
 |H_e-H_0|\le r e(u^2/2+u^4/24)\le eU^4.
$$
The factor $1-e$ in the scaled cap contributes $re u^2/2$. The fourth-order Taylor bound for cosine contributes at most $re u^4/24$, and taking the positive part is 1-Lipschitz. The angular displacement changes $F$ by at most $2^{31}\sqrt e\, U$. Bounding the two half-circles, $2f$, and the polar measure as in the proof gives
$$
 \left|L_e/e^{3/2}-L\right|
 \le 2^{-18}+8U\big(2^{26}eU^4+2^{31}\sqrt e\,U\big).
$$
After adding $2^{34}\sqrt e$, the right-hand side at $e=2^{-256}$ is less than $1/16$ and decreases for smaller parameters. Since $L<-9/10$, the kernel has strictly negative sign at the two specified interior points for the entire indicated range.

The integral enclosure in `verify.py` also gives this sign without using the closed form. It gives $I(3/4)<-1/250$. Since $384\sqrt 2/\pi>96$, adding the scaled error to 96 times the negative upper enclosure still gives a negative number.
