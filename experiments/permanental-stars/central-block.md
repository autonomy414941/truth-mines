# The central block is a star

Let $J_2$ be the matrix with every entry $1/2$ and $B=J_2\oplus[1]$. We prove the full chord inequality for $B$ in $\Omega_3$. This supplies a nonpermutation star even though Theorem 2.1 of the 1998 paper fails at other points of the same edge.

For $A=(a_{ij})\in\Omega_3$, set $v=1-a_{33}$, $r=a_{13}-a_{23}$, $s=a_{31}-a_{32}$ and $h=(a_{11}+a_{22}-a_{12}-a_{21})/2$. The last row and column give $0\le v\le1$ and $|r|,|s|\le v$. The sum of the top-left block is $2-v$, so $|h|\le1-v/2$. With $m=2-v$ the full matrix is
$$
\frac14\begin{pmatrix}
 m-r-s+2h&m-r+s-2h&2(v+r)\\
 m+r-s-2h&m+r+s+2h&2(v-r)\\
 2(v+s)&2(v-s)&4(1-v)
\end{pmatrix}.
$$
At $B$ all four coordinates vanish. Write $g(t)=\operatorname{per}((1-t)B+tA)$. Expanding its six monomials gives $8g(t)=4-8vt+Qt^2+Ct^3$, where
$$
Q=4h^2-r^2-s^2+9v^2,\qquad
C=-4h^2v+4hrs+3(r^2+s^2)v-3v^3.
$$
The chord deficit multiplied by eight is $t(1-t)[Q+(1+t)C]$. The bracket is a convex combination of $Q$ and $E=Q+2C$. The first quantity is at least $4h^2+7v^2$. For the second,
$$
 E=4(1-2v)h^2+8hrs+(6v-1)(r^2+s^2)+(9-6v)v^2.
$$

* If $0\le v\le1/4$, completing the square bounds the first two terms below by $-4r^2s^2/(1-2v)\ge-8v^4$. The other terms sum to at least $-2v^2+(15/2)v^2$. Thus $E\ge5v^2$.
* If $1/4\le v\le1/2$, discard the nonnegative first term and use $8hrs\ge-4|h|(r^2+s^2)$. The coefficient of $r^2+s^2$ is then bounded below by $8v-5\le0$. Since $r^2+s^2\le2v^2$, we obtain $E\ge(10v-1)v^2\ge0$.
* If $1/2\le v\le1$, use $2v-1\le v^2$ and the bound on $|h|$ to bound the first term below by $-4v^2(1-v/2)^2$. The next two terms sum to at least $(8v-5)(r^2+s^2)\ge-2v^2$. Hence $E\ge(1-v)(3+v)v^2\ge0$.

This proves the chord inequality for every $t\in[0,1]$ and every $A\in\Omega_3$.
