# Four equal coorbital weights and one unrestricted weight

**Draft candidate.** The five-site angular system is locally complex isolated at each physical point if four masses are equal and the fifth is arbitrary positive. The earlier physical charts then yield a finite one-primary neighbourhood for normalized satellite weights sufficiently close to each such vector. Huangfu–Meng arXiv:2610.31036v1 prove the real equal-five classification; the claim here is complex isolation with one arbitrary outlier, not a new equal-weight classification.

Use the [2+3 pole reduction](coorbital-five-site-intermediate-pole-obstruction.md). With inverse large-amplitude parameter s² and remaining small-triplet shape coordinate y, normal moment elimination gives V_B(y)+constant+s D(y)+O(s²). Here V_B is the signed direct potential on the triplet reciprocal moment-zero line. At a pole its limiting value is critical and D=0.

## Equal large pair

If the large pair is equal, its limiting inverse moment and pair direct-energy derivative are zero at ratio -1. The shifted moments alpha=s² T_+, beta=T_- are now O(s²) and O(s³) respectively. The latter follows from the large-pair normal row since its internal direct derivative vanishes to order zero; any small-triplet effect from varying that pair ratio in the moment coords carries s². The small-triplet inverse moment is then O(s³). The large-pair direct energy changes by O(s⁴), and the direct long-edge terms at fixed shape have no s² term. Thus the effective profile is V_B(y)+constant+s D(y)+O(s³).

At a limiting point y0 write the first nonconstant term of V_B as c(y-y0)^k with k>=2. If D'(y0) is nonzero, stationarity forces y-y0 of order s^(1/(k-1)), and the energy at order s^(k/(k-1)) has leading term -(k-1)c(y-y0)^k, contradicting constancy even when k>2. Hence D=D'=0. Write t_j=sqrt(b_j) and D proportional to sum B_j eta_j t_j with eta_j in {1,-1,i,-i}. The derivative along projective scaling also vanishes by homogeneity, so D'=0 on the weighted reciprocal line says eta_j t_j³ is common. Put v_j=eta_j t_j; their cubes have phases eta_j² and sum B_j v_j=0. If all squares agree, the distinct v_j form the three cube-root rays, and the positive zero sum forces equal weights. If two squares agree and the other differs, two distinct cube-root rays cannot positively combine to give the third member of that same root set (including either endpoint); if the two agree their angular coordinates coincide, already excluded. Thus the small-side three weights must also be equal. In the four-equal-one-outlier family this leaves only the all-five-equal case, already handled.

## Equal small triplet: nonregular critical shapes

Normalize the small weights to one. On (w_1,w_2,w_3)=(1,t,-1-t) let G_j be its signed edge potentials, L_j=G'_j/G_j and E_j=(G'_j)². Stationarity implies sum G'_j=0, so (sum E_j)²-4 sum E_i E_j=0 (sum over i<j) and
```
V_B² = sum G_j² + sum_{i<j}(E_k-E_i-E_j)/(L_i L_j).
```
All L_j are nonzero on the distinct nonzero chart. Put J=(t²+t+1)^3/(t²(t+1)^2). Exact rational simplification gives J=0 or F(J)=1024 J³+39168 J²+381024 J+111537=0, and V_B²=(324 J²+6237 J+2187)/(4 J-27)^2. The accompanying script checks both identities. F is irreducible modulo 5 and hence in characteristic zero, and V_B² is not rational on this cubic field (its degree-two numerator and denominator are not proportional). Its conjugate values are distinct, so a nonreal root J has nonreal V_B². This is impossible since the limiting constant energy must be real and the other direct term is the signed real antipodal-type large pair.

The cubic has one real root in (-1/3,-1/4). It is represented by w=(1,-1/2+iy,-1/2-iy) with R=|-1/2+iy| between one and two: here J=(1-R²)^3/R^4, decreasing from zero to -27/16. Its six permutations up to scale exhaust the degree-six t fibre, being distinct outside the permutation-fixed values J=0,27/4,infinity. Take square roots of 1/w_2,1/w_3 to be conjugates a+ib,a-ib with a,b positive. Then a²=(R-1/2)/(2R²)<1/4 and b²=(R+1/2)/(2R²)>1/4. A signed sum of the three square roots is either real nonzero or ±1±2ib. No ratio of two such sums is purely imaginary (for two nonreal sums the real part of numerator times conjugate denominator is ±1±4b²). This excludes cross-energy cancellation and leaves only the regular triplet.

## Regular triplet: exact cubic discriminants

At J=0 the triplet is equilateral; its signed direct stationary signs all agree. Indeed the three torques have a common factor times differences of incident signs, so one vanishes, implying the common moment multiplier is zero and hence all vanish. The two signed sums of square roots at the regular shape are either zero or twice sixth roots of unity up to a common scale. Cancellation between the perpendicular phases therefore requires both sums zero; signs in each large-pair row are coherent.

In this four-equal family the large pair is (1,x²), x>0. Write w_j=omega^j+T omega^(2j)+H, j=0,1,2, in a projective chart fixing the omega coefficient. The regular triplet has T=H=0 and the common direct sign is B=±1. The large pair sign is A=±1 and the relative cross-row sign is W=±1; conjugation fixes the first cross phase to +i. Put
```
L=A*x³*(1-x²)/(2*(1+x²)²),   C=1-x^4,
H2=(2L-C)/3,  D0=i+W*x³,  D1=i-W*x^5.
```
Here L is the signed large-pair direct derivative in its moment 1+x² a at a=-1/x², and C is the inverse moment there. The regular triplet energy has cubic T coefficient c=B*17 sqrt(3)/16 and mixed TH coefficient d=-B*5 sqrt(3)/4. These follow by expanding each edge as B/sqrt(3) times the square root of (1+T omega^i+H omega^-i)(1+T omega^j+H omega^-j), divided by 1+T(omega^i+omega^j). Each edge's T³ and TH multipliers are 17/16 and -5/4.

In the moment variables alpha=s² T_+, beta=T_-, the indirect potential is constant-alpha beta/(2s²). The regular moment solve gives beta=2L s²+O((s,T)^3), H=H2 s²+O((s,T)^3), and a+1/x²=O((s,T)^3), since the small triplet's direct derivatives vanish at regularity and sum 1/w_j=-3T+O((T,H)^2). The pair direct term linear in a+1/x² cancels the corresponding part of the indirect term, leaving 3L s² T. The coherent direct cross sum uses sum sqrt(1/w_j)=-(3/2)H+(9/8)T² to these orders, and sum w_j^(-3/2)=3 at regularity. The latter contributes 3D1 s³ via the next long-edge coefficient. The resulting degree-three effective energy is
```
c T³+(9/8)D0 s T²+(d H2+3L)s² T+(3D1-(3/2)D0 H2)s³.
```
All higher terms are analytic of total order at least four. The shape equation implies T=O(s) since c is nonzero. For a subsequential k=T/s, the cubic obtained by setting s=1 must vanish together with its derivative, from constant energy and stationarity. For all eight sign triples the real and imaginary numerator polynomials of its discriminant in x are coprime in Q(sqrt(3))[x]. The exact gcd script excludes any real positive x. This proves the regular case too.

The pole exhaustion now covers the one-outlier family. The prior finite-ball coorbital transfer and radial grouping charts give an open normalized weight neighbourhood at each fixed member of this family in the physical six-body problem. No single uniform threshold for the entire outlier range, or result for arbitrary exceptional ratios, is asserted. Author proof with exact SymPy checks only; no independent review or Lean verification is claimed.
