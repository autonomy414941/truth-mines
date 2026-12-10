---
status: settled
---

# Two published upper bounds for multipartite quadrilateral Ramsey numbers

Write $r_p(C_4,k)$ for the least part size that forces a monochromatic four-cycle in every $k$-edge-coloring of a complete balanced $p$-partite graph.

## Two vertices per part

Let $k\ge2$ be even, set $N=k^2+k+2$, and take $p=N/2$. Wu, Sun, Zhang and Radziszowski prove $\mathrm{ex}(N,C_4)<(k+1)N/2$ for every such $k$. With $p$ parts of size two, each vertex has degree $N-2=k(k+1)$. At least one of the $k$ colors therefore has at least $(k+1)N/2$ edges. This gives $r_p(C_4,k)\le2$ at this endpoint and for every larger $p$. [Wu et al., Theorem 1](https://www.cs.rit.edu/~spr/PUBL/cws14.pdf)

For even prime powers $k\ge4$, the Lazebnik–Mubayi coloring of the complete graph on $k^2+1$ vertices avoids a monochromatic four-cycle. Restriction to $p$ vertices rules out part size one whenever $p\le k^2+1$. Together the two bounds give $r_p(C_4,k)=2$ throughout $(k^2+k)/2+1\le p\le k^2+1$. [Lazebnik and Mubayi](https://www.math.uic.edu/~mubayi/papers/hypramsub.pdf)

## Counting edges across one part

For $p,k\ge2$ and part size $n\ge1$, put $E=\binom p2 n^2$. Dybizbański and Rowshan use a color with at least $\lceil E/k\rceil$ edges and a part incident to at least $w=\lceil 2\lceil E/k\rceil/p\rceil$ edges of that color. Their test distributes those $w$ incidences as evenly as possible among the $(p-1)n$ outside vertices. If the resulting sum of $\binom d2$ exceeds $\binom n2$, two outside vertices share two neighbors in the part.

A cut cap $M$ satisfying $k\lfloor pM/2\rfloor<E$ gives $M+1\le w$. The balanced sum is nondecreasing in the number of incidences. Any upper bound obtained by the same test at $M+1$ therefore follows from their Theorem 2.2. Table 1 gives $r_4(C_4,6)\le17$ explicitly. [Dybizbański and Rowshan, Theorem 2.2 and Table 1](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p258.pdf)
