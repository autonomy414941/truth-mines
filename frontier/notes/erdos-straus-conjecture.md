---
status: obstructed
related: [erdos-straus-conjecture]
summary: Published parametrizations give both prime-denominator channels, and Stewart's modulus 278460 subsumes the modulus 1260 for numerator five.
---

# Three unit fractions with prime denominator

## Verified obstructions

- **Two channels for general numerators.** Fix $K\ge4$ and a prime $p\nmid K$. For a representation of $K/p$, Mond and Portier's Lemma 2.1 gives two cases. Clearing denominators in Type I gives $b(Kacu-1)=pc+a$. In Type II it gives $Kabc\,u=p(a+b)+c$. Taking $(A,B,C)=(c,a,b)$ in the latter gives $KABC\mid p(B+C)+A$. These are the two congruences in the proposed prime characterization. [Mond and Portier, Lemma 2.1](https://doi.org/10.1007/s40993-022-00339-4)
- **Squares for numerators divisible by four.** Wang's square obstruction excludes $(4acd-1)\mid cs^2+a$ for positive $a,c,d$. For $K=4h$, taking $d'=hd$ gives exactly the obstruction with modulus $Kacd-1$. Trybushnyi's Proposition 9.1 concerns the second moment of a sieve weight under independent events. Excluding square integers from a congruence class gives no corresponding bound on that moment. [Wang, Square-Zero Identity](https://doi.org/10.5281/zenodo.24670670) · [Trybushnyi, §9](https://arxiv.org/html/2611.14167v2#S9)
- **Divisor filters for numerator four.** In the remaining Mordell classes, a divisor $q\mid p+1$ with $q\equiv3\pmod4$ gives Obláth's decomposition. For $q\mid(p+3)/4$ with $q\equiv2\pmod3$, use shift $c=3$ and the coprime divisors $1,q$ in the fixed-shift criterion. Their sum is divisible by three. [Fixed-shift criterion and Obláth's formula, Theorems 2.6 and 3.1](https://arxiv.org/html/2608.24035v1)
- **Numerator five.** Stewart covers $n\ge3$ outside $1\bmod 278460$. Since $278460=221\cdot1260$, this includes every such $n$ outside $1\bmod1260$. For $n=2$, use $5/2=1+1+1/2$. Stewart also checked a range exceeding $10^8$. [Chiu, Yuan and Li, introduction, citing Stewart p. 203](https://arxiv.org/html/2502.19198v1#S1) · [Crux Mathematicorum, p. 30, citing Stewart pp. 203–206](https://smc.math.ca/wp-content/uploads/crux-pdfs/Crux_v5n01_Jan.pdf#page=31)
- **Divisors of the smallest denominator squared.** For ordered solutions at a prime $p$, [Bradford, §§1–2](https://arxiv.org/pdf/2403.16047) gives the Type I and II tests $d\mid x^2$ with $d\equiv-px$ and $d\equiv-x$ respectively modulo $4x-p$, with $d\le x$ in Type II. A proposed common obstruction assumes $q\ge3$, $q\mid 4x-p$ and $p\equiv x\equiv1\pmod q$ to make both targets equal to $-1$. These assumptions force $q\mid3$, so this recovers only the shift filter modulo three. For larger moduli one must allow other residues.
