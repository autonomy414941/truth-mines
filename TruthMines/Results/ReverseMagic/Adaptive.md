# More resource qubits than output qubits in adaptive stabilizer preparation

Paper proof, 26 December 2026. The resource may itself be an arbitrary entangled state prepared at any prescribed bounded depth. We allow general Clifford circuits interleaved with Pauli measurements and arbitrary classical choices on every branch. Discarded stabilizer workspace is free. We first prove a finite interpolation inequality, then build a family of Hamiltonians on which it crosses the output size. The preparation upper bound uses a different order of operations.

## 1. Result

Use the following finite adaptive protocols. Start with stabilizer states of arbitrary finite size. Free operations are Clifford gates on any wires, appending stabilizer states, projective measurements of any Pauli, classical randomness and processing, and discards. All choices may depend on the history. Count the following resources along a branch.

* Supplying a fresh m-qubit state produced on those m qubits from zeros by a depth-D circuit costs m. The circuit may use arbitrary disjoint one- and two-qubit gates per layer. Supply as many such states as desired, with choices made adaptively. In particular a pure resource may have global entanglement. All wires used in preparing these resources are counted. Ancillas used solely in the stabilizer protocol are unrestricted.
* An arbitrary unitary in the complex linear span of a binary space of j Pauli labels costs j, for j<=b. The operators in the space need not commute. In particular an arbitrary-angle Pauli rotation on any number of wires costs one. A gate on k given wires costs at most 2k. An arbitrary diagonal gate on k wires costs at most k. The same costs apply after Clifford conjugation.

A Pauli measurement has two outcomes with projectors (I±P)/2. Recorded outcomes permit conditioning, and one may designate a subset of successful leaves. Any bound on the probability of an event at these leaves is a **joint** bound. A protocol asked for a normalized postselected state must also account for the success probability.

**Theorem.** There is a family of real rational frustration-free commuting-projector sums H_N with bounded degree and locality and Theta(N) terms, on an unbounded sequence of N qubits, with the following property. For every fixed D,b there are constants delta,c,e>0 such that the probability of obtaining a leaf of cost at most (1+delta) N and spectral energy at most e N is at most exp(-c N), for large N. More precisely one may choose which N wires to keep, depending on the branch, with completely unrestricted garbage.

Thus even a batch of slightly **more** than N qubits of shallow quantum advice, followed by unconstrained adaptive stabilizer processing, cannot sample the low-energy band with appreciable probability. A useful special case permits multiple rounds of global Cliffords, arbitrary adaptive Pauli measurements, and entire parallel batches of non-Clifford gates acting in bounded binary Pauli spaces. For example between arbitrary Cliffords allow a layer of arbitrary gates diagonal in the computational basis on disjoint bounded-size blocks on all N output wires, possibly on additional wires too, and still a small positive linear allowance of any other charged resources. Unbounded support of the Pauli axes themselves is harmless. Allowing a whole arbitrary SU(2) gate at every site costs more in this list. Section 7 treats those gates separately.

On the same family the probability at a positive energy density is also exponentially small for zeros followed by arbitrary fixed initial depth, one global Clifford and free discard of any width. This assertion does not count the wires in the initial circuit. The two assertions are different. The family can be chosen so it also has a ground state prepared exactly by two Cliffords with one intervening parallel layer of one-qubit phases and O(N²) total width. Thus the first bound does not exclude arbitrarily wide one-layer phases, nor a general second level of the magic hierarchy. The constants in the first bound may depend on D,b. No upper bound on all polynomial preparations, no NLSS result and no decision hardness are implied.

For comparison, Coble, Coudron, Nelson and Nezhadi [arXiv:2310.01347v2](https://arxiv.org/abs/2310.01347), Theorems 1 and 3, give a rotation count inequality through N on the D-state model and an Omega(N) bound together with NLTS. See also Beverland, Campbell, Howard and Kliuchnikov [arXiv:1904.01124](https://arxiv.org/abs/1904.01124) for stabilizer nullity as a resource bound, and Parham [arXiv:2504.19966v2](https://arxiv.org/abs/2504.19966) for the hierarchy of alternating shallow and Clifford stages. Here crossing N is for **shallow entangled input qubits** with adaptive stabilizer processing. A single-axis rotation count alone can exceed two per output qubit by a stabilizer expansion, as in the earlier rotation-density and adaptive-rotation-density notes. Section 7 retains that separate quantitative conclusion on the present coded family.

## 2. A finite adaptive comparison

Fix a positive contraction T on N output qubits. Extend by identity for each extra wire. Define two operational quantities.

* A(k) is the supremum of its expectation on unit vectors on any W>=N wires stabilized by at least W-k independent signed Pauli conditions. It allows arbitrary states inside each stabilizer space, even if they are expensive to produce.
* B(t) is the supremum of its expectation after a **single** unitary Clifford on a tensor product of fresh resource states, free stabilizer ancillas and any final discard. Use at most t resource qubits. Besides the depth-D states, permit arbitrary pure states on at most b qubits each. This is a unitary protocol with no intermediate measurements.

For integer k,t>=0 any adaptive protocol as in Section 1 has

    Pr[cost<=t and T accepts] <= A(k) + 2^(t-k-1) B(t).                         (A1)

The second term is unnecessary if t<=k. This is a finite inequality for arbitrary T, including projectors of large rank. The proof uses a stabilizer subgroup tracked along the actual trajectory. It need not be the complete group of its current state.

Purify the classical choices by conditioning on the random coins, and defer tracing out wires by leaving them idle. We may append any pure stabilizer ancillas, using a pure stabilizer purification for stabilizer mixtures. The unnormalized branch vector x is stabilized by a group S of rank W-r. Initially r=0. Keep another representation

    x = sum_i a_i C_i (resource product_i tensor stabilizer_i),

where each input uses at most the spent number of resource qubits. Each C_i is Clifford. We may use fresh zero wires and keep them through the protocol. After operations requiring them, they are zero on the actual vector. They need not be zero on a summand of the displayed expansion. Write L=sum |a_i|. We track a representation, without optimizing it. Initially L=1. At a node with spent cost u associate the weight

    w = L² 2^(r-u).

The sum of child weights is at most the parent weight. Here are the operations verifying this claim.

1. Free Clifford gates and stabilizer ancillas preserve r and L, by transporting S and adjoining the new stabilizers. Appending a counted m-qubit state leaves L unchanged and adds m to both r and u. This allows the resource and even m to depend on the entire history.
2. If a measured Pauli P anticommutes with a member G of S, each unnormalized outcome is

       (I±P)x/2 = (I±P G)x/2.

   The operator (I±P G)/sqrt(2) is Clifford, since PG is skew-Hermitian and a Pauli up to phase. In each child use this Clifford on the whole expansion with a factor 1/sqrt(2). Transport S by the same Clifford. Both children have the original r. If P commutes with S and its label lies in S, the measurement is deterministic up to a vanishing branch. Otherwise it commutes and is independent. Adjoin the measured sign to S, decreasing r by one, and use the two-term Pauli expansion of each projector. Each child has L_child<=L. This proves the weight assertion in all cases.
3. Let U be a charged unitary with label subspace V of dimension j. Map V to the sign syndromes of S by commutation. Put h equal to the rank. Keep in S only words commuting with all of V, losing h stabilizers. Thus r increases by h and u by j. The point is that the cost in L is at most **2^((j-h)/2)**. The following explicit coherent realization proves this even for noncommuting axes.

Choose a binary basis of the kernel and complete it with h labels of independent syndrome. Write B_z for an ordered product on the kernel coordinates z, and A_y for an ordered product of h Hermitian Pauli representatives with coordinates y. The products A_y B_z are distinct Paulis up to phases. By normalized Hilbert-Schmidt orthogonality,

    U=sum_(y,z) c_(y,z) A_y B_z,                 sum |c_(y,z)|²=1.

For fixed z put q_z=(sum_y |c_(y,z)|²)^(1/2), skipping zeros. First apply B_z. It preserves the signs of S. Supply the h-qubit resource with amplitudes c_(y,z)/q_z and use controlled Paulis in the chosen order to apply A_y. Each controlled Pauli is Clifford, including the sign of its representative. The syndrome of the result on S is the known injective linear function of y, relative to the original signs. For each coordinate choose the product of signed stabilizers reading that bit of the syndrome. Add the bit into its own resource control by the Clifford

    [(I+G)/2] tensor I + [(I-G)/2] tensor X,

using the chosen signed product G. It is controlled G in a Hadamard basis on that control. These steps restore the resource controls to zero on the actual input. Their result on x, with the fresh wires, is q_z^(-1) sum_y c_(y,z) A_y B_z x. This reasoning applies to x regardless of its entanglement with earlier discarded wires. Apply these fixed linear maps to the whole expansion of x and then sum with coefficients q_z. Individual summands need not satisfy S. By Cauchy-Schwarz, sum_z q_z<=2^((j-h)/2). The number of resource bits used in each summand increased by h<=j. This completes step 3.

There is no cost to adaptively selecting a fixed final set of N wires or a final Clifford permutation. Each leaf of cost at most t with r<=k contributes at most A(k) times its ordinary probability. Every other counted leaf satisfies r>=k+1, and its unnormalized acceptance is at most L² B(t) by the triangle inequality after applying the positive square root of T. Here L²=w 2^(u-r)<=w 2^(t-k-1). Summing and using the weight invariant proves (A1). The same argument allows arbitrary additional postselection events represented by restricting the leaf set. It also applies by truncation to protocols halting almost surely.

## 2a. A quadratic inequality with no threshold parameter

Here is a stronger comparison for projection tests. Its fixed-input form is the finite theorem of the AdaptiveOverlap package. Use an arbitrary finite register with Hermitian signed Pauli words, both signs included. For a nonzero vector x let S(x) be all the signed words fixing x and s(x) its cardinality. Write b(x) for the maximum of ||Q C x||² over all Clifford unitaries C, where Q is any orthogonal projection. Take 0<=epsilon<=1. For **every** set of pairwise commuting signed words with no opposite pair, suppose at most M members have ||Q P Q||>epsilon. The full Pauli family works, as do the abstract word systems in Statement.lean. For a unit vector v and **any** finite adaptive tree of Clifford operations, Pauli measurements and acceptance decisions on this register, the joint success p with Q satisfies

    p (p-epsilon) <= (1-epsilon) M b(v)/s(v).                                (A4)

Free auxiliary stabilizer space can be included in the initial vector, using Q tensored with identity. Measurements, permutations and that identity permit arbitrary adaptive discard. No common choice of a successful record is required. In particular p<=epsilon+sqrt((1-epsilon) M b(v)/s(v)). If v has many exact stabilizers, (A4) charges for the ability to turn the extra stabilizers created by measurements into increased target overlap.

Here are details. In the fixed-input setting attach to each subnormalized x the cost h(x)=(1-epsilon) M b(x)/s(x), setting h(0)=0. Clifford gates do not increase this cost. At a measurement anticommuting with a stabilizer both outcomes are scaled Clifford images. If neither sign is deterministic and the measurement commutes with S(x), both children have at least twice the stabilizer size by disjoint cosets. Each has b(child)<=b(x), since its two summands are x and a signed Pauli translate, averaged. Thus the sum of h over children never increases. For d=||x||² and y=||Q x||², the group average of the stabilizers is the projection onto their common fixed space. Its compression by Q has norm <=epsilon+(1-epsilon)M/s(x), so

    y (y-epsilon d) <= d h(x).

At a rejected leaf use y=0. Summing the tangent inequality (2t-epsilon)y<=t² d+h(x), valid for all real t by the square (y-t d)², and setting t=p proves (A4). The Lean proof propagates upper bounds on h, avoiding existence of a maximizing Clifford.

These estimates also apply to the stronger resource model in Section 1, on paper. Suppose the test at each counted leaf is an orthogonal projection, possibly chosen by the record, and assume B(t) applies to all these choices. Suppose M on W wires can be taken to be mu times 2^W, for every allowed choice. With y,d as above, use the subgroup S tracked in Section 2. It has size 2^(W-r). Thus y-epsilon d<=(1-epsilon) mu 2^r d. Also y<=B(t) w 2^(u-r). At counted leaves their product gives

    y (y-epsilon d) <= (1-epsilon) mu 2^t B(t) w d.

Use zero for uncounted leaves and the same tangent inequality. Since sum w<=1 one obtains

    p (p-epsilon) <= (1-epsilon) mu 2^t B(t).                                 (A5)

This proof of (A5) directly treats unbounded classical adaptivity in the choice of the next fresh supply in any finite tree. Neither a union bound over transcripts nor an extra factor for possible ranks is present. If costs are unrestricted, replace the left side with the sum over leaves of 2^(-u) y (y/d-epsilon) / B(u) and the right side with (1-epsilon) mu. Omit zero denominators, which imply y=0. This latter form profiles both the distribution of expenditures and the individual conditional successes.


## 3. A concrete expanding code with a small Pauli response

We give the input and the local isometry explicitly. Start with the binary Tanner family in PhaseSeparation.md Section 2. The code facts used here are those of Golowich and Kaufman, [ITCS 2024, 54](https://doi.org/10.4230/LIPIcs.ITCS.2024.54), Corollary 11 and Theorems 12, 13, 16, and the protected-band argument of Wei, Han, Li and Liu [arXiv:2609.40220v1](https://arxiv.org/abs/2609.40220), Lemma 20. We summarize their use.

On n data bits the binary check failures give a commuting real rational projector sum of bounded degree with Theta(n) terms. The number of logical bits is Omega(n). Along any sequence of single-bit Pauli steps reaching a nontrivial logical Pauli, at least one component passes distance alpha n to its own stabilizer row span before reaching the endpoint. The small-set expansion bound applied to a minimum representative gives syndrome weight Omega(n) at that step, and also rules out a logical endpoint of smaller positive distance. In the list of syndrome sectors through energy e_0 n, join sectors by all Pauli words of weight <=a_0 n taking one to the other. For sufficiently small e_0,a_0 any closed path has stabilizer label. Indeed relative to the starting sector each partial syndrome has weight <=2 e_0 n, and interpolating one edge costs at most the incidence bound times a_0 n. This would violate the preceding barrier for a nontrivial logical return. Each syndrome sector is a Pauli translate of the code. Choose identifications by paths in each component. Pauli commutation and the closed-path property then make every edge act trivially on a common logical factor of dimension r>=exp(rho n) for some rho>0. Thus on this **entire** low band every operator supported on at most a_0 n data bits compresses to identity on that factor tensored with an operator on the remaining coordinates. Use the systematic Hadamard choices of PhaseSeparation.md so one ground state has full flat amplitudes with a binary quadratic sign. This only changes local bases.

Choose a large odd integer s not divisible by three. Put q=2^s and identify the binary strings of length s with the finite field of q elements in a fixed basis. Write tr for the absolute field trace. Choose distinct nonzero c_0,c_1. Define

    v_i(x)=q^(-1/2) (-1)^tr(c_i x^7)          for i=0,1,
    J|0>=(v_0+v_1)/sqrt(2),       J|1>=(v_0-v_1)/sqrt(2).

The vectors v_0,v_1 are orthonormal because x to x^7 is a permutation, as 2 has order three modulo 7. The columns of J are real rational with entries 0 or ±2^(-(s-1)/2), having disjoint supports determined by tr((c_0+c_1)x^7). Every nonidentity Pauli P on one block obeys

    ||J* P J|| <= eta = 12/sqrt(q).                                          (A2)

Indeed a Pauli is up to phase a shift a and a trace character b. In the basis v_i the off-diagonal matrix elements are normalized additive character sums of degree seven with nonzero leading coefficient. They have modulus <=6/sqrt(q) by the Weil bound, for example [Wan and Wang, Eq. (1)](https://www.math.uci.edu/~dwan/IndexChar.pdf). For equal coefficients and nonzero a the degree-six term under the trace can be replaced by its square root using trace invariance under Frobenius. The coefficient of x^5 is c_i a², nonzero, giving a bound 4/sqrt(q). For a zero shift and a nontrivial character the diagonal vanishes. The operator norm bound follows from the Frobenius norm of the two by two compression. The same conclusion for real Paulis with a scalar phase covers Y letters.

Extend J to a rational orthogonal matrix by successive Householder reflections. At each data bit append s-1 zero pins, giving one penalty for the event that these pins are not all zero. Conjugate all penalties and the data checks by the product of the local orthogonal matrices. This is H_N on N=sn physical qubits. It has all the asserted structural properties. Only a fixed choice of s is needed before D,b are selected.

The encoded flat ground state has a binary sign. In block coordinates x_i substitute tr((c_0+c_1)x_i^7) into the quadratic data sign and add sum_i tr(c_0 x_i^7). This is precisely the new sign, since on its support a column of J agrees in sign with v_0. It is a sum modulo two of functions on at most two constant-size blocks. Each function on an ordered pair gives a constant number of Walsh coefficients. Starting with plus states, copy all the indicated parities by Clifford gates into O(N²) clean bits, apply the corresponding single-bit phase gates in one parallel layer and uncompute. This is an exact CQC upper bound with all workspace restored.

## 4. Two compressions

For lambda>0 let Q(lambda) project in encoded coordinates onto the data band from Section 3 and at most lambda n sites with defective pins. It contains the low band H_N<=min(e_0,lambda)n. It has the same logical factor of dimension r>=exp(rho n), and the identity-on-logical property for all operators supported on at most a_0 n sites. This follows by taking matrix elements on the pin bits. Two estimates, at two different cuts, will be needed.

For **any** fixed z>0 choose lambda(z)>0 sufficiently small. On Q(lambda(z)) any Pauli P touching at least z n sites has compressed norm <=exp(-gamma(z) n), with gamma(z)>0. To see this, separate the two pin spaces into sectors by the set of defective sites. Between two such sectors the norm is at most eta^((z-2 lambda)n) by (A2), dropping data constraints and using the product of the other pin projections. There are at most exp(2 n H(lambda)) pairs of sectors for small lambda, with H binary entropy in nats. Take lambda small enough. External Paulis do not change the bound.

First take z=a_0, fixing Q_0. For every Pauli including any extension to additional qubits,

    Q_0 P Q_0 = I_log tensor T_P + error,        ||error||<=exp(-gamma_0 N),    (A3)

where T_P can be zero, and gamma_0>0 absorbs the fixed size ratio. We will keep this comparison fixed while later reducing the final energy threshold. The distinction avoids a circular choice of the exponent.
## 5. Bounding the unitary resource term

We estimate B(2N) for the projector Q_0. A tensor product of the allowed resource states on <=2N wires is the result of a depth-D' circuit on those wires for a fixed D'=D'(D,b). Indeed a pure state on <=b qubits has a bounded exact synthesis by arbitrary one- and two-qubit gates. Alternatively retain the state as a single b-qubit gate in this argument. The other wires may be taken to be zeros, absorbing a stabilizer Clifford into the final unitary Clifford.

Only 2N additional zeros need be retained. In fact pull a Pauli generating list on the N outputs backwards through this Clifford. The restrictions of the 2N pulled-back words to the zero register have at most 2N independent X masks. A binary change of coordinates by CNOTs and swaps on that register moves all masks onto at most 2N of its bits while preserving the initial zeros. On the others there are only I and Z letters. Delete these letters. The remaining generators obey the exact Pauli pair relations, because the deleted letters commute. They are realized as pulled-back output generators by a Clifford on the reduced space. To verify this last elementary fact, successively take a pair of anticommuting labels, map the first to Z on one wire by single-bit basis changes and CNOTs, normalize the second to X there using phase and controlled Pauli gates, and recurse on the labels commuting with that pair. Signs can be corrected by Paulis. All products retain their original expectations since each dropped Z fixes zero. Thus the entire marginal is preserved. We have W<=4N wires.

Let phi be this final pure state before discard and let Z be the conjugate of the input number of ones through the circuit. The Pauli coefficient one-norm of each term is at most a constant K, since before the last Clifford it has bounded support. Conjugation by a Clifford permutes signed words. For t>=1,

    F=(I-Z/W)^t

is a positive contraction, fixes phi, and has Pauli coefficient one-norm <=(1+K)^t by expansion. Suppose p=<phi,Q_0 phi> is positive and put theta=Q_0 phi/sqrt(p). The logical average sigma of theta is the maximally mixed state on the logical factor tensored with the nonlogical marginal. Hence ||sigma||<=1/r. Since F fixes phi, <theta,F theta>>=p. By (A3),

    p <= Tr(sigma F) + 2 exp(-gamma_0 N)(1+K)^t.

Pick v>0 so small that the number of W-bit strings of weight <vN is at most exp(rho n/2) for all W<=4N and all large N. For instance take 4 H(v/4)<rho/(2s), padding to 4N bits in the counting bound. Below vN the contribution to Tr(sigma F) is at most exp(-rho n/2). Above it the norm of F is at most exp(-v t/4). Choose t=floor(c_0 N) with c_0>0 sufficiently small depending on K and gamma_0. This proves B(2N)<=exp(-c_B N) for some c_B>0. Smaller energy projections obey the same bound. For the separate unrestricted initial-width assertion in Section 1 apply Exponential.md directly to (A3).

## 6. Crossing the number of output qubits

Put k=floor((1-alpha)N), with 0<alpha<1/4 chosen sufficiently small after c_B. We estimate A(k) at a new cut, using an arbitrary state stabilized by a group S of rank >=W-k. Project its labels to the N physical outputs. The kernel has dimension at most W-N because it consists of commuting independent labels on W-N wires. Thus the image dimension is >=N-k>=alpha N. A uniform element of S projects uniformly to that image. The proportion of elements supported on less than z n output sites is at most

    2^(-alpha N) sum_(j<z n) binom(n,j) 4^(s j) <= exp(-c_A N)

for some c_A>0 by choosing z>0 small enough. The pin threshold in Section 4 can now be decreased to lambda<=min(lambda(a_0),lambda(z)). Put Q=Q(lambda) and let P_S denote the average of the signed group, its joint passing projection. Then

    ||Q P_S Q|| <= exp(-c_A N) + exp(-gamma(z) n).

This is the bound on acceptance on **every** stabilized vector, since ||P_S Q P_S||=||Q P_S Q||. It also covers arbitrarily many ancillas and any choice of the output wires. In particular it bounds A(k) for the actual band H_N<=e N with e=min(e_0,lambda)/s.

Choose delta>0 and alpha above so that (delta+alpha) log 2 < c_B/2. Then (A1) at t=floor((1+delta)N) proves the theorem, by decreasing the final exponential constant. The rate c_B and the logical test Q_0 were both chosen **before** alpha or the new cut. No rate uniform over all D is required.

For the same choices, the quadratic proof (A5) applies directly. Any commuting set of signed Paulis with no opposite pair has at most 2^(W-N) words above each fixed output label. To see this, translate that fiber by one of its members, forget signs, and use isotropy of the resulting labels on the external wires. Thus for epsilon=exp(-gamma(z) n) one can take

    mu=2^(-N) sum_(j<z n) binom(n,j) 4^(s j) <= 2^(-(1-alpha)N).

This gives the same exponential conclusion. For a single fixed resource input of m<=t qubits before the adaptive Clifford protocol, s(v)>=2^(W-m) and b(v)<=B(t), so (A4) alone suffices. All auxiliary-width factors cancel before any limiting argument.

As a consequence any successful output with conditional mean at most e N/2 must have success probability at most 2 exp(-c N) if the counted cost restriction holds on its successful branches. For an unrestricted-cost protocol whose final mean is o(N), the probability of spending at most (1+delta)N tends to zero, by positivity and the spectral bound. These conclusions charge no cost to ordinary feedforward.

One variant allows any prescribed depth d of arbitrary gates **on the outputs after discard** for free, also chosen by the history. In this variant choose the coded family of OutputLayers.md for d, before D,b, using the positive-rate input there. The support argument at the end of that note gives (A3) after pulling back by any such last unitary, as well as the second, arbitrarily small fixed z estimate. Indeed for each nonidentity physical Pauli letter there is the uniform local rejection (1) there, and a linear number of such letters gives a linear disjoint selection. Decrease the pin threshold after z is chosen. Use supremums A and B also over these last unitaries. The proof is otherwise unchanged. This variant does not assert the signed flat upper bound or the numerical rotation constants below.

## 7. Quantitative single-axis and one-qubit costs on the coded family

For large s the same H_N of Section 3 admits a stronger count if the charged operations are individual Pauli rotations and arbitrary single-qubit unitaries only. Put C=4-2 sqrt(2). For every

    g < 1/(2 log_2 C)

one may choose s so that at a fixed positive density and for some c>0 the joint probability of low energy and cost <=g N is <=exp(-c N), costing **one per arbitrary-angle Pauli rotation and two per arbitrary one-qubit unitary**, even with free stabilizer operations as before. In particular the bound crosses two full layers of arbitrary single-site Z rotations and one layer of arbitrary single-site unitaries. The point here is the simultaneous entangled-resource obstruction on a single coded family.

Let B=J J* be the one-site validity projection. For any stabilizer state with unrestricted ancillas the probability that a given set of t sites is valid is at most

    [ 2 (eta+(1-eta)/q) ]^t.

Indeed on t sites the density is q^(-t) times the sum of signed stabilizers supported there. The trace of one Pauli against B has modulus <=2 eta off the identity, and is 2 on the identity. Expand the product of the t factors eta+(1-eta) 1[identity]. The count of group elements supported in a specified j-site subset is at most q^j by isotropy. This gives the bound. The argument allows all entanglement between the sites. For at most lambda n defective sites, a union bound over possible defect sets therefore gives

    exp(n H(lambda)) [2 (eta+(1-eta)/q)]^((1-lambda)n).

By (A2), for any fixed xi>0 this is at most 2^(-(1/2-xi)N) by taking s large and lambda sufficiently small. The data constraints can only reduce the probability.

The stabilizer expansion along an unnormalized trajectory uses coefficient one-norm L. A Pauli measurement gives sum of squared child norms at most L², using the triangle inequality on the two outcome norms of each normalized stabilizer summand. The nonzero projected summands normalize to stabilizer states. A charged gate costing j multiplies L² by at most C^j. Here are details for the constants, also in the prior adaptive-rotation-density note. After extracting a Clifford the rotation angle t is in [0,pi/4], and

    exp(i t P) = (cos t - sin t) I + sqrt(2) sin t exp(i pi P/4).

The squared coefficient sum is <=1+(sqrt(2)-1)²=C. Up to overall phase a single-qubit unitary is a real unit vector in the quaternion coordinates I,iX,iY,iZ. The signed coordinate vectors, all signed pairs of equal magnitude 1/sqrt(2), and all signed quadruples of magnitude 1/2 are Clifford vectors. In the last case the induced real three-dimensional rotation is a signed permutation by the quaternion formula. The polar of their convex hull, in ordered absolute coordinates a>=b>=c>=d>=0, has constraints a<=1, a+b<=sqrt(2), a+b+c+d<=2. Its squared radius is C². For a direct finite check put t=sqrt(2)-1, u=1/sqrt(2), v=1-u. The vertices in the chamber, obtained by taking four equalities from the seven inequalities, are

    (1,t,t,t²), (1,t,v,v), (1,t,t,0), (1,t,0,0), (1,1/3,1/3,1/3), (1,0,0,0),
    (u,u,v,v), (u,u,2v,0), (2t,2v,2v,0), (u,u,0,0),
    (1/2,1/2,1/2,1/2), (2/3,2/3,2/3,0), (0,0,0,0).

Polarity gives the one-norm bound C. Consequently sum_leaf L² C^(-cost)<=1. The triangle inequality at the final spectral projection now gives the desired joint bound by taking xi small enough that g log_2 C<1/2-xi. The argument works for the same adaptive stabilizer model including arbitrary garbage, but does not give this larger numerical coefficient for the unrestricted shallow resources of Section 1.

The abstract fixed-input inequality (A4) is proved in Lean in AdaptiveOverlap. The other assertions here, including the state families, quantitative specializations, (A1) and (A5), are paper results. The code input, the spectral estimates and the protocol reduction are separate steps. The explicit state-preparation upper bound and this lower bound are consistent because the number of parallel one-bit phases in the upper bound is not constrained by g N.
