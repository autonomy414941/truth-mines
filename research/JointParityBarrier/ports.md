# From a joint local verifier to a presented family

This is the dictionary needed to apply the abstract bound. All weights below belong to the **normalized output**. If only a sublist has a representation, the guarantee must account for the rest.

## Independently addressed ports

For a fixed seed of probability $p$ allow a deterministic two-party protocol of depth at most $r$ on $s,t$, with arbitrary computation at each party. The leaf fixes the length of a list of at most $K$ qubit ports, their owners and an arbitrary joint rejection effect $0\preceq G\preceq I$ on that list. At a left port its owner writes a site name as an arbitrary function of $s$ and the transcript. At a right port the owner uses $t$ and the transcript. The same address space is shared by all seeds. At first assume distinct sites in a single realized list.

Each transcript defines a rectangle of compatible local inputs. This follows inductively by intersecting only the speaking party's local condition at each message. Extend local addresses arbitrarily off the rectangle. Expand $G$ in the tensor Pauli basis on the list. There are at most $4^K$ coefficients, each of magnitude at most one by the normalized trace formula. Split each string as the product of its left and right portions. Use a factor $\sqrt{p|\alpha|}$ on each side for coefficient $\alpha$, its phase on one side, and the two local rectangle indicators. These products sum to the seed contribution exactly. Incompatible inputs give zero before any use is made of the list.

For a left Pauli $X^x Z^z$ mark $(i,0)$ for its $X$ bit and $(i,1)$ for its $Z$ bit on wire $i$. Reverse the two conventions on the right. Both marks are used for $Y$. Overall phases have no effect on swapping. The parity of the intersection is the symplectic commutation sign, for **any two indices**, even from unrelated seeds or transcripts. This gives
\[
                 k\le2K,\qquad c\le2^r4^K.
\]
Indeed every product of Paulis is unitary and the sum of all seed probabilities is one. Fixed support checks, including any label-independent local penalties, are special cases. Any mixture of tests inherits the largest bound when they use a common marking convention. For $r=0$, a seed can still measure an entangled projector of all its ports. For example, a Bell projector on a left and a right port is allowed. The next seed can use either wire in either role. No small commutator or small incident weight is needed.

If every test uses only a fixed common set of registers plus terms commuting with *all* left factors, those commuting terms can also be inserted as right factors with empty marks, provided the row and column estimates include their weights. In particular a fixed expensive test is not automatically free.

## Aliases

When the list can repeat addresses there are two distinct models.

**Sequential gates.** A fixed chronological circuit may touch the same wire repeatedly. Expand each gate on its slots, including the effects on the return path for a measurement. Assume distinct slots within each elementary gate, and count all slot occurrences, including the return path, in a bound $K$. In a resulting word, collect left Paulis and right Paulis separately. A right-before-left crossing on a coincident qubit gives a sign only for anticommuting letters. Each possible crossing sign can be separated by the three-coordinate intersection formula of the proof, with support at most two per letter. This gives a finite cost independent of the memory size. More precisely, pad the chronological slots by identities to a power of two, $L=2^{\lceil\log_2 K\rceil}$ for $K\ge1$. At a binary merge of two adjacent intervals interchange the right substring of the first with the left substring of the second. The sign uses the symmetric differences of the original masks in those substrings. Each half of an interval of length $m$ has at most $m$ marks. The squared norm cost per merge is at most $3^m$. Summing $m$ at each level gives $L$, so
\[
              k\le2K,\qquad c\le2^r4^K3^{L\log_2 L}.
\]
Here and below separating several scalar kernels uses tensor products of their two feature vectors. Put the coordinates of these vectors into the index of the presentation. A bound on either squared norm multiplies the corresponding row or column budget. The Pauli coefficients contribute at most $4^K$ even for arbitrary gates of norm at most one.

**A measurement chosen by the equality pattern.** A leaf may instead prescribe a separate effect for every partition of the list into equal-site classes. Enumerate these partitions. First enforce the partition within each side using separate indicators. For a class represented on both sides impose equality of the two representative names by the dot product of coordinate unit vectors. Having enforced these matched equalities, the remaining condition is disjointness of the sets $S,T$ of unmatched names. A collision of an unmatched class with a matched one is already forbidden on its own side. The identity
\[
 \mathbf1_{S\cap T=\varnothing}
    =\sum_{D} \mathbf1_{D\subseteq S}(-1)^{|D|}\mathbf1_{D\subseteq T}
\]
has squared norms $2^{|S|}$ and $2^{|T|}$. Choose one representative for each class, expand its effect on the distinct representatives, and use the equality indicators before adding the products. Off-pattern products can use repeated sites in their fixed local order since their coefficient sums to zero. Each sign support still has at most $2K$ marks. With $\mathcal B_K$ the Bell number,
\[
              k\le2K,\qquad c\le 2^r\mathcal B_K\,8^K .
\]
Consequently a fixed promise forces $r+K\log_2(K+1)=\Omega(n)$. In this model the logarithm is necessary. Fix disjoint ordered lists $U,V$ of $m$ wires each. The left side supplies $U$ in fixed order and $V$ in the permutation coding $s$. The right side supplies $V$ in fixed order and $U$ in the permutation coding $t$. The equality pattern of $4m$ slots recovers both permutations. For $m!\ge2^n$ the effects indexed by the partitions can return the correct scalar rejection probability immediately. This upper example counts *port occurrences*. Its classical table of templates is unrestricted.

## Private registers

A left gate can also be a contraction on any private space and its marked qubits, and a right gate may use a disjoint private space. An operator-valued Pauli coefficient on the private space is a normalized partial trace after multiplying by a Pauli. Its norm is at most one by averaging compressions in an orthonormal basis. Private factors on opposite sides commute and need no marks. The same proof works, even for arbitrarily large private spaces. The common physical witness can be entangled across all registers. A change of basis common to all labels and all factors preserves the presentation. A common work register that is touched from both sides needs to be counted in the joint model.

## Approximation

If a normalized physical output is within operator norm $\epsilon$ of a presented positive contraction, then every expectation changes by at most $\epsilon$. Apply the theorem to the presented family at thresholds $a+\epsilon,b-\epsilon$ when $b-a>2\epsilon$. Dropping a total weight $\epsilon$ of positive terms without renormalizing leaves completeness at most $a$ and reduces the certified NO threshold by at most $\epsilon$. Large consistency weights therefore matter unless they, too, have a controlled presentation.

## Limits

The lower bound charges globally computed shared advice to the communication budget. An arbitrary jointly chosen effect with a freely computed scalar coefficient can already decide inner product. The proof compares outputs on all label pairs. A promise on allowed inputs can exclude that comparison. The theorem does not require efficient evaluation of local address functions, but it does require a common presentation across inputs. Conditional on the chosen model the resulting obstruction is unconditional.
