# WOWII 199: statements proved in this session

Notation. G finite simple graph, c(H) number of components, kappa vertex connectivity,
t(G) order of a largest induced tree. A set S has surplus sigma if c(G-S) >= |S| + sigma.
The components of G-S are called comps. A set with surplus >= 2 is a scattering set; a graph
with a scattering set has no Hamiltonian path (a path meets at most |S|+1 comps).

## Lemma R (reduction)
Let c(G-S) >= |S|+sigma and Y a subset of S. Then S' = S\Y has c((G-Y)-S') = c(G-S) >= |S'|+sigma+|Y|,
every induced tree of G-Y is an induced tree of G, and G-Y is connected if |Y| < kappa(G).

## Lemma B (base). Let G be connected and sigma in {3,4}. If c(G-S) >= |S|+sigma then t(G) >= sigma+2.

Proof. Put tau = sigma+2 and take a counterexample (G,S) with |V(G)| minimum: G connected,
c(G-S) >= |S|+sigma, t(G) <= tau-1. S is nonempty because G is connected.

(1) |S| >= 2. If S={v}, v has a neighbour in each of the >= sigma+1 comps; these neighbours and v
    induce a star on >= sigma+2 vertices.
(2) Every v in S is a cut vertex of G. Otherwise (G-v, S-v) is a smaller pair with surplus sigma+1,
    so t(G) >= t(G-v) >= tau.
(3) If a comp C has |C| >= 2, every c in C is a cut vertex of G. Otherwise (G-c, S) is a smaller pair:
    C-c is nonempty and contributes at least one comp.
(4) Let L be the set of vertices of degree 1. |V| >= 3 and a vertex of degree 1 is not a cut vertex, so
    by (2),(3) every leaf is a singleton comp whose neighbour is in S. For v in S let p(v) be the number
    of leaves at v; v is loaded if p(v) >= 1. G1 := G-L is connected and contains S.
(5) Let u be a vertex of G1 with G1-u connected. If u is in S then u is loaded; if u is not in S then {u}
    is a comp, N(u) is contained in S and |N(u)| >= 2.
    Proof. G-u = (G1-u) + L and every leaf not at u hangs on S-u, which is nonempty and inside G1-u.
    If u in S is unloaded, G-u is connected, against (2). If u is not in S and its comp has >= 2
    vertices, all leaves hang on S inside G1-u, so G-u is connected, against (3).
(6) If v != w are loaded and d = dist(v,w), a shortest v-w path contains no leaf; with all leaves at v
    and at w it is an induced tree on d+1+p(v)+p(w) vertices. Hence d+p(v)+p(w) <= tau-2.
    sigma=3: any two loaded vertices are adjacent and have exactly one leaf each.
    sigma=4: d <= 2; d=2 forces p(v)=p(w)=1; d=1 forces p(v)+p(w) <= 3.

Case A: G1 has a cut vertex. G1 has two end blocks B, B' with cut vertices x, x'. Every vertex of
B-x is a non-cut vertex of G1 and has all its neighbours in G1 inside B. By (5) the vertices of B-x are
loaded vertices of S or singleton comps u with |N(u)| >= 2, N(u) in S and N(u) in B. If B-x had no vertex
of S, such a u would have N(u) inside {x}. So B-x contains a loaded u and B'-x' a loaded u'.
u and u' are not adjacent (they lie in different blocks only), so d >= 2.
  sigma=3: contradiction with (6).
  sigma=4: d=2, p(u)=p(u')=1 and the common neighbour is x=x'=:z. This holds for all pairs of end
  blocks, so all end blocks contain z, z is the only cut vertex, and G1 = B_1 u ... u B_r (r >= 2) with
  pairwise intersection {z}. Put S_i = S n (B_i - z) (nonempty, all loaded) and J_i = (B_i - z) \ S
  (singleton comps with neighbours in S_i u {z}). Every vertex of S_i is adjacent to z and has exactly one
  leaf. Take u_1 in S_1, u_2 in S_2 with leaves l_1, l_2: T0 = {l_1,u_1,z,u_2,l_2} induces a path on 5
  vertices, so no further vertex has exactly one neighbour in T0. Therefore r=2 (a vertex of S_3 sees only z),
  z is not a loaded vertex of S, and each c in J_1 satisfies (c~u_1 iff c~z) for every u_1 in S_1; as c has
  a neighbour, c~z, so z is in S, and likewise for J_2. If z is not in S then J_1=J_2 are empty, {z} is a
  comp and c(G-S) = |S|+1. If z is in S then |S| = |S_1|+|S_2|+1, the comps are the |S|-1 leaves and
  J_1 u J_2, so |J_1|+|J_2| >= 5 and z with J_1 u J_2 induces a star on >= 6 vertices. Contradiction.

Case B: G1 has no cut vertex. By (5) V(G1) = S u I1 where every vertex of S is loaded and I1 consists of
singleton comps with >= 2 neighbours, all in S. The comps are L u I1, so sum p(v) + |I1| >= |S|+sigma.
Write N1(v) = N(v) n I1.
  sigma=3: by (6) S is a clique and all p(v)=1, so |I1| >= 3. For v != w the set
  {v,w} u leaves u (N1(v) symdiff N1(w)) induces a double star, so N1(v)=N1(w). Every c in I1 has a
  neighbour, so N1(v)=I1 and v with its leaf and I1 is a star on >= 5 vertices. Contradiction.
  sigma=4, S not a clique: let v,w in S be non-adjacent. By (6) d=2 and p(v)=p(w)=1. A common neighbour
  y in S would be loaded and give a tree on 6 vertices, so all common neighbours are in I1 and one exists.
  For c in N1(v) n N1(w) the path l_v,v,c,w,l_w is induced, so N1(v)=N1(w). Any other y in S is
  non-adjacent to v or to w (no common neighbour in S), hence p(y)=1 and N1(y)=N1(v). So all N1 are equal
  to I1 and all p=1, |I1| >= 4, and v with its leaf and I1 is a star on >= 6 vertices. Contradiction.
  sigma=4, S a clique: p(v)+p(w) <= 3 and 2+p(v)+p(w)+|N1(v) symdiff N1(w)| <= 5 for all pairs.
  If some p(v0)=2, all others have p=1 and N1(w)=N1(v0); as before N1(v0)=I1, |I1| >= 3 and the star at
  v0 has >= 6 vertices. If all p=1 then |I1| >= 4, |N1(v) symdiff N1(w)| <= 1 and |N1(v)| <= 3. Fix v and
  c1 in I1 \ N1(v), and a neighbour w of c1: N1(w) = N1(v)+c1. Every u in S has N1(u) within distance 1
  of both, so N1(u) is N1(v) or N1(v)+c1. Every c != c1 has a neighbour, so c is in N1(v). Thus
  N1(w)=I1 has >= 4 elements and the star at w has >= 6 vertices. Contradiction.  QED

Remark. The statement fails for sigma=5 with bound 7: an edge vw, five leaves at v, two leaves at w and
three common neighbours of v,w among them (S={v,w}, 7 comps) has t=6.

## Theorem S. If G has a scattering set and kappa(G) = k is 2 or 3, then t(G) >= k+3.
So a counterexample to WOWII 199 with kappa <= 3 has no scattering set.
Proof. |S| >= k. Remove k-1 vertices Y of S: G-Y is connected and S\Y is nonempty with surplus k+1
(Lemma R). Lemma B with sigma = k+1 gives t(G) >= t(G-Y) >= k+3.  QED
(k=1 is the known case: t <= 3 implies alpha <= 2.)

## Other small facts
- Minimum cut: if S is a vertex cut with |S| = kappa and c(G-S) >= |S|+2, every v in S has a neighbour
  in every comp (else S-v is a smaller cut), giving a star on kappa+3 vertices.
- Twins: if u,v are adjacent with N[u]=N[v], an induced tree on >= 3 vertices contains at most one of
  them. So replacing vertices by cliques of twins keeps t (when t >= 3).
- Joins: let G = G1 v G2 (complete join) have no Hamiltonian path. Then (up to symmetry)
  pc(G2) >= |G1|+2, where pc is the path cover number. Since pc(H) <= max(1, alpha(H)-kappa(H)) for every
  graph H (Chvatal-Erdos applied to H v K_r), alpha(G2) >= |G1|+2+kappa(G2) >= kappa(G)+2, and a vertex of
  G1 with an independent set of G2 is a star on >= kappa(G)+3 vertices. So no join is a counterexample.

## Corollary H (hereditary form of Lemma B)
Define ss(G) = max over disjoint vertex sets W, S' with G[W u S'] connected of c(G[W]) - |S'|.
Then ss(G) >= 3 implies t(G) >= 5 and ss(G) >= 4 implies t(G) >= 6 (apply Lemma B to F = G[W u S']).
Hence WOWII 199 for kappa = 2 (resp. 3) follows from the tree-free statement
  Q_k: every k-connected graph without a Hamiltonian path has ss(G) >= k+1      (k = 2, resp. 3).
Q_k is false for k=1 (the net has ss=1). Computed: Q_k holds for every non-traceable graph with
kappa >= 2 on at most 11 vertices (1,112,630 graphs at n=11).

## Structure lemma for graphs with no induced tree on 5 vertices (hand proof, checked for n <= 10)
Let G be connected with t(G) <= 4, I a maximum independent set, |I| >= 4, and r0 outside I with
N_I(r0) = {1,2,3}. Then
 (a) every w in I-{1,2,3} has a neighbour r_w adjacent to r0 with N_I(r_w) = {w} + two of {1,2,3};
 (b) if |I| >= 5 there are i,j in I such that every vertex outside I has trace on I equal to {i,j,w},
     {i,j}, {i}, {j} or {w} (w in I-{i,j}), and every w in I-{i,j} has a vertex of trace {i,j,w};
     vertices of traces {i,j,w}, {i,j,w'} with w != w' are adjacent.
Proof sketch. {r0,1,2,3} is a largest induced tree, so every other vertex has 0 or >= 2 neighbours in it.
For r adjacent to r0 the double star gives |N_I(r) symdiff {1,2,3}| <= 2; for r non-adjacent to r0 with a
common neighbour in I the tree r-i-r0 plus leaves gives |symdiff| <= 1. If w had no neighbour adjacent to
r0, a shortest path w-r''-z-r0 forces z to see 1,2,3 and then {z;1,2,3,r''} is an induced K_{1,4}.
Applying the same to the centre r_w gives (b).

## Proposition N. A counterexample with connectivity k >= 2 has at least 2k+4 vertices.
Proof. Let G be k-connected without a Hamiltonian path and t(G) <= k+2. By Chvatal-Erdos (path form)
alpha >= k+2; take I independent with |I| = k+2 and R = V \ I. Every vertex of I has >= k neighbours,
all in R, so |R| >= k. A vertex of R adjacent to all of I is the centre of a star on k+3 vertices, so
every r in R misses at least one vertex of I. If |R| = k every vertex of I is adjacent to all of R,
contradiction. If |R| = k+1 every vertex of I misses at most one vertex of R, so there are at most k+2
non-edges between I and R and every r misses one vertex of I, except possibly one r that misses two.
Add a new vertex z adjacent to all of I. In the balanced bipartite graph between I and R+z (parts of
size k+2) non-adjacent u in I, v in R have d(u)+d(v) >= (k+1)+k >= k+3, so it has a Hamiltonian cycle
(Moon-Moser); deleting z gives a Hamiltonian path of G. Contradiction. QED
(Computed for comparison: structures with |R| = k+1 for k = 4, 5 and |R| = k+2 for k = 4.)

## Proposition M. If S is a scattering set of a counterexample with connectivity k, then |S| >= 2k+1.
Proof. Every v in S sees at most k+1 comps (star), every comp has >= k neighbours in S, so
k(|S|+2) <= (k+1)|S| and |S| >= 2k. Let |S| = 2k. Then there are exactly 2k+2 comps, every v sees exactly
k+1 comps (set D(v)) and every comp has exactly k neighbours. For v != w in S with D(v), D(w) meeting, a
double star (v~w) or a path through a common comp plus leaves gives |D(v) symdiff D(w)| <= k, hence
|D(v) n D(w)| >= k/2+1; adjacent v,w with disjoint D would give a tree on 2k+4 vertices. So "D meets" is
transitive (two sets meeting D(u) in more than half of it meet each other), and since G is connected all
pairs meet. Then sum over pairs of |symdiff| = sum over comps of k(2k-k) = (2k+2)k^2 must be
<= k * k(2k-1), which is false. QED
