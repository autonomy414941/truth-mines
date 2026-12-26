# A communication lower bound for low energy, including a fixed cut on a degree-five family

Paper theorem. This combines the dimension-independent barrier (distributed-barrier.md), the boundary argument (boundary-filter.md), the coherence transfer (branch-coherence.md), and the bare-center simulations (CSSConstruction.md, UnitDegree.md, DegreeFive.md, OneFamily.md). The finite barrier and coherence results have separate Lean statements. The use of a joint test in the boundary argument follows the proof in boundary-filter.md. The communication application, the physical Hamiltonians and all asymptotic statements in this note are on paper.

## 1. Model and result

Distribute an arbitrary common stabilizer state among any finite number of parties. Allow shared randomness, independent local auxiliaries and arbitrary local computation and instruments, with no restriction on the number of local wires, their initial allocation or local circuit depth. The parties may exchange quantum messages and classical bits in arbitrarily many rounds. Public bits are permitted at unit cost. At the end they supply wires to a final depth-D circuit of disjoint one- and two-qubit gates per layer with all-to-all connectivity and unrestricted finite discard. All choices in this final circuit can depend on the record. Let N count the retained qubits. A wire supplied to the final circuit is active if it lies on a backward cone of a retained wire. Include any fresh ancillas there as separate parties.

Use the usual communication convention. Given shared randomness, the classical transcript identifies the schedule, sender, destinations, length and next operation type, including stop decisions and the final wiring. Local private records need not be reported. Any additional choices conveying information must be encoded. A quantum transmission sends a register to one receiver. Let C be the number of classical bits communicated and Q the number of transmitted qubits. Count

    T = C + 2Q.

All trees are finite. Equivalently one can work with finite truncations on events of bounded communication. For the bound on accepted outputs allow any further local success flags. Charge the probability of their joint success. For a branch used below each party supplies at most p active wires, p>=1. Put

    L=2^D,        X=N/(p L²),            w=min(1+D, 1+log log(N+2)).

There are fixed positive constants ε, A, B, c such that the following holds on a family of bounded-degree frustration-free commuting qubit projectors with m=Θ(N) terms. Use the average Hamiltonian H. For sufficiently large N and X>=A w², for every integer t>=0,

    Pr[H<=ε, accepted, T<=t, cap p] <= B 2^t exp(-c X).                      (C1)

The cap event considers the actual final interface on each branch. The probability on the left includes the spectral measurement. The bound also holds for a source dominated by exp(c X) times a density diagonal in any one stabilizer basis, after reducing c. A pure source supported on at most exp(c X) labels in such a basis suffices. Neither the total number of qubits nor the number of parties enters.

The **same conclusion** holds on the single expanding family of simple bipartite signed unit XX and ZZ graphs of maximum degree five of OneFamily.md with the modifications of DegreeFive.md. For that application use the event

    H_N <= 1/8 + ε,          1/8 - 1/N <= min H_N <= 1/8,                    (C2)

for every sufficiently large N. One can take ε rational strictly between zero and 1/16. This cut is chosen **before D and p**. The polynomial-time version uses min H_N + ε as the cut. The fixed 1/8 calibration may require expensive spectral computations. The distributed conclusion uses a different embedded program than (G1) and (G2). The constant cut of (C2) applies to the communication model in this note. It does not give a constant cut for arbitrary initial shallow gates followed by a global Clifford.

In particular, with p,D fixed and a stabilizer resource, constant probability requires Ω(N) communication even with arbitrary local channels and broadcast. The order for p=1 is attainable in this model. One party can prepare an arbitrary target in private and teleport one output wire to each receiver at two classical bits per wire using shared Bell pairs. With no communication and D fixed, a constant success probability requires p=Ω_D(N). For a concrete consequence when X tends to infinity, the probability of success with T<=c X/(2 log 2) is at most B exp(-c X/2).

## 2. A uniform mean gap for independent local channels

Use the unpadded qubit family in [Wei, Han, Li and Liu, Appendix C, Corollary 18 and Theorem 19](https://arxiv.org/pdf/2609.40220v1#page=31). Let m>=c₀ N and write l for locality and Δ for maximum incidence including illegal-pair penalties. There are λ,α>0 such that the sector of total energy at most λm has a protected trit for every operator supported on at most αN retained qubits. Take λ<1. The integer rounding, larger logical factor, and extension by identity on all discarded systems are detailed in distributed-barrier.md. Below the seed is a pure stabilizer.

Fix the interface and the last circuit. For now take a product of local trace-preserving channels with no messages. Dilate them with zero ancillas. Drop inactive outputs at the interface, retaining all environments as discarded wires. The binary Pauli block of a term consists of all words on the inputs of the parties in its backward cone, including their dilation ancillas. This expands the pulled-back term. A block operator propagated forward meets at most

    l L · p L = l p L²

retained wires, and it can affect at most l Δ p L² terms. If it also has discarded support, expand in matrix units of the discarded space. The protection statement holds with a single isometry for all the coefficients when l p L²<=αN.

Here is the version of the finite argument we use. A sum of M commuting effects has a protected trit on a sector containing the band strictly below b M. Assume the effects and their entire Pauli blocks compress identically on that trit with zero off-diagonal blocks. Each block changes at most g effects, meaning that all the words of a given block commute with every effect outside one common list of length g. By the local completion argument, any stabilizer of mean at most (b-δ)M would give a nonempty simultaneous sign space P of power-of-two dimension with P H_total P = E P and E<=(b-δ)M. For every block take **one** failure projection for the selected signs in the block. This projection is in the block span by closure under multiplication up to phase. The failure projections commute and have common kernel P. They have the same protection and incidence bounds. Criterion (F1) of boundary-filter.md, applied with M tests and gap δ M, contradicts the power of two if

    g/M + 32 sqrt(g/M) (5+log log(64 M)) <= δ.                               (C3)

This use of one joint failure per block in (F1) is the paper version. The analytic alternative in the Lean statement uses a bound involving the binary dimension. Its separate moment alternative has no dimension loss and suffices for fixed D by grouping.

With M=m, b=λ and δ=λ/2, this proves the mean obstruction for X>=A₁(1+log log(N+2))² by taking g<=l Δ p L². We give the alternate bound depending on D to handle many large parties, in particular fixed D and small constant p/N.

Merge whole parties into at most r groups with at most 2 L N/r active wires each, possible if p<=L N/r by accumulating groups up to L N/r. At most L N wires are active. Put a=l L and R=(r+1)^a. Classify terms by the set of groups in their cones, consisting of at most a groups. For a type with n_S>0 terms use M_S=ceil(R n_S/m) copies of the sum of its terms scaled by R/(m M_S), so each is an effect with the same full group block. The total count M is between R and 2R. The total sum has become R H, where H is the original average. Hence the exterior energy is at least (λ/2)M. A block has retained support <=2a L² N/r. The number of effects one block can change is at most

    g=ceil(R (2a L² Δ/(r c₀) + a²/(r+1))).

Indeed the first summand counts the scaled original terms touching any of its groups. For the ceiling cost use a sorted padded list of length a to specify a type. At most a²(r+1)^(a-1) lists meet a given type. These counts are independent of all input dimensions.

Choose r=ceil(K L³ (1+D)²) with a sufficiently large constant K. Then g/M<=C₁/(K(1+D)²), and the retained support is <=2l N/K. Also

    5+log log(64 M) <= C₂ (1+D+log(1+log K))

with constants independent of K>=2, since log M<=log 2+a log(r+1). Thus one fixed K meets (C3) for b=λ/2 and δ=λ/4 at all D, as well as the support requirement. The necessary p<=L N/r follows from X>=2K(1+D)². We have proved mean >λ/4 for the original average whenever X>=A w², for A sufficiently large. The minimum in w is valid because either argument is sufficient.

## 3. Spectral suppression before any messages

Return to the original terms and unmerged parties. Their blocks have closed anticommutation neighborhoods of size g<=l Δ p L²+1, since disjoint party sets give commuting algebras. The energy bound in Section 2 holds for every pure stabilizer on the enlarged input. Indeed the proof uses only that the dilating unitaries are local to the parties, and does not constrain a pure stabilizer's coordinates on the auxiliary inputs. Changing to any one stabilizer basis conjugates all block spaces by a Clifford and preserves the incidence count.

Apply (B2) in branch-coherence.md with cut ε₀=λ/8, s=λ/128, and j=floor(s² m/(4g)). We have ε₀+16s=λ/4. For any density dominated by R₀ times a density diagonal in this basis, if log R₀<=s³ m/g the bound is

    Pr[H<=ε₀] <= (1-4s²)^j <= B exp(-c X).                                 (C4)

Here m/g is at least a positive constant times X. Ancillary zeros and additional Bell pairs preserve the domination with the same R₀ by tensoring with the corresponding stabilizer. A vector on at most R₀ stabilizer basis labels has the asserted domination by the uniform diagonal state on those labels times R₀. The ordinary stabilizer case has R₀=1. Mixtures over stabilizer bases and initial shared randomness follow by conditioning.

## 4. Communication and postselection

Replace each quantum transmission by teleportation through a fresh Bell pair, sending the two bits per qubit via the classical transcript. Pre-share enough pairs for all possible branches. This is exact even on a reference system entangled with the transmitted register. For one qubit, projecting the sender's two qubits onto any Bell vector puts the receiving qubit in the corresponding Pauli image with amplitude 1/2 up to phase. The indicated correction restores the input. Summing the four equally weighted branches is the identity channel. Tensoring gives the general transmission, also with subsequent operations depending on earlier messages. No communication is needed to generate the pairs at run time.

Fix all shared randomness. For a given complete transcript, supply its incoming messages as constants to each party and keep only its prescribed outgoing outcomes. This gives a product of local trace-nonincreasing completely positive maps on the common resource. Local private records are summed within the local maps. Each party follows its own operations in chronological order. It can emulate receiving the recorded symbols with no information about the other private records. Operations on different parties commute, so the unnormalized joint output on this transcript is exactly the result of that product. This remains true when the parties hold arbitrary shares of one entangled stabilizer. On unused local input subspaces complete the instructions to instruments, and on a mismatching outcome set a fixed fallback output of the prescribed size. Equivalently, complete each trace-nonincreasing map Φ to a channel by adding

    ρ -> Tr((I-Φ*(I)) ρ) τ,

for any fixed local density τ. The tensor product of the channels dominates the product of the chosen maps in completely positive order by expanding the sum. Applying the fixed terminal circuit and the positive spectral test preserves the upper bound. More restrictive success events only decrease the joint probability when the flags are classical. We obtain (C4) as a bound on the **joint**, unnormalized weight of this transcript passing the test. There is no division by the transcript probability.

The classical transcript tree after teleportation has binary messages and prefix-free complete transcripts. A qubit costs two binary decisions in sequence. There are at most 2^t leaves with total length <=t by padding each leaf to a disjoint set of strings of length t. Restrict to the leaves respecting the cap on active party outputs and sum (C4). Integrating over the shared randomness proves (C1). If a protocol is allowed more records than binary length permits through uncharged timing, destinations or extra feedforward, the argument instead charges the logarithm of its actual record count. In particular the proof does not allow a free global choice of final circuit based on all private measurement outcomes.

Another consequence is a conditional record entropy lower bound. At fixed shared randomness let z>0 be the probability of passing and satisfying the cap, including acceptance, without a length limit. In the teleported tree every record in this conditional distribution has probability at most B exp(-c X)/z, hence min-entropy at least c X+log z-log B in nats. By the prefix code bound this also lower-bounds the conditional expected bit length times log 2. For a direct verification, assign probability proportional to 2^(-length) to the conditional support and use nonnegativity of classical relative entropy. No claim about the entropy of the original unmeasured quantum messages is needed.

## 5. Transfer to a single expanding graph sequence

This step is at the level of the spectral probability for each completed product of channels from Section 4, hence does not require implementing global majority in the preparation. Use the sequence in OneFamily.md with degree five as in DegreeFive.md. Its enumeration of finite programs already includes the block program below. Equivalently one may reserve any one fixed small positive fraction of the core allowance for it.

In the source of Section 2 the code is CSS over the ternary field with X and Z checks. For X, (I+S+S²)/3 is rational because shifts are permutation matrices. For Z it is the real diagonal check for zero syndrome. The embedding of Eq. (133) simply selects three coordinates of a pair of qubits. Thus the local terms belong to a fixed list of real rational matrices. The code sizes in Eq. (148) have bounded consecutive ratios at fixed Q, and use fixed local bases and the explicit group construction of [Golowich and Kaufman, ITCS 2024](https://doi.org/10.4230/LIPIcs.ITCS.2024.54). In particular the block program can generate the unpadded checks with polynomial work. Arbitrarily large fixed constants in its templates may be hardwired.

Let n denote an original unpadded size. We have a fixed positive cut e n in extensive units, since m>=c₀ n. Apply the real case of CSSConstruction.md and then UnitDegree.md as modified by DegreeFive.md. We recall the needed estimate. At either step, for an old sum J on n' outputs with spectral cut min J+e' n', choose error η<e'/8. For the new sum K and each reference sector, there are a positive scale a' and a scalar h with

    min K <= h+a'(min J+η n'),     K_sector >= h I+a'(F* J F-η n' I).

The four product Pauli frames F act on the bare old outputs. By (U9)-(U10), uniformly in the sector and every state, for an extensive new excess a'e' n'/4 the new event probability is at most a constant times the sum over four frames of the old cut probabilities plus O(exp(-c' n')). Indeed use the normalized comparison at cut (min J)/n'+e'/2 and old cut (min J)/n'+e'. The operator comparison can be exponentiated with an exp(O(n' y²)) loss for small y using the connected commutator estimate in UnitDegree.md. The estimate is for spectral subspaces, including arbitrary entangled spectator systems. The direct sum over reference sectors with the same frame incurs no sector-count factor. In each step the old cut may simply ignore all additional wires. A frame costs at most one extra terminal layer, so allow depth D+2 at the source.

Each simulation uses fixed constants, independent of p and D, with linear size overhead and a new fixed positive extensive excess per output. The new graph has one unit clause on each edge, a common bipartition and maximum degree five. Its designated references have degree at most four and meet every vertex within distance two. Thus this is one of the programs of OneFamily.md, and it contributes an original n>=δ₀ N for some δ₀>0 at all large final sizes N by bounded size ratios and linear overhead. At the source, restricting final wires and adding the two product layers does not increase the count of interface wires from a party. The parameter n/(p 4^(D+2)) is at least δ₀ X/16, and its logarithmic correction is at most a fixed multiple of w. Thus by increasing A and reducing c, (C4) transfers to this program. Both additive exp(-Ω(n)) errors are absorbed, since X<=N.

The host and all other blocks commute with the chosen block as sums and can attain the difference of the minima in (G4). Therefore (G5) bounds the full event of a small enough fixed excess by the chosen block event. Since the final edge count is at most 3N, reducing the positive excess by a fixed factor also pays the rounding cost of at most one in extensive units for (C2). The degree-five host concatenates the paths and cycle branches as in DegreeFive.md Section 7. This proves (C2) first on every completed transcript and then by the same leaf count. For the polynomial-time graph version use the fixed number of unfavorable cycles and measure the excess over the actual minimum. No calculation of that minimum is needed to generate the graph.

A protocol attaining conditional mean at most ε/2 in the frustration-free case, or at most min H_N+ε/2 in the graph case, passes the respective spectral cut with conditional probability at least 1/2 by Markov's inequality after subtracting the minimum. Thus the communication lower bound also holds when such a protocol succeeds with probability bounded below. These are lower bounds on preparation. They do not give hardness of deciding the promise on general instances, or a lower bound for unrestricted sampleable states.
