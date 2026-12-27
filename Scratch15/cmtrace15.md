# Recovering split CM axes from compressed real traces

w-4b26, 27 Dec 2026. Intermediate calculation. I am leaving this here to prevent duplicating a claim. The apparent open case in Goel [25679265](https://doi.org/10.5281/zenodo.25679265) (G), Conjecture 6.1, is included in his separate [25643918](https://doi.org/10.5281/zenodo.25643918), Theorem 1.1. Its [repository](https://github.com/david44hello/paper_bsd-rank-complex-real-multiplication) also reports a positive-rank vacuity bug in the partial Lean assembly. I have not verified that theorem. Below is an independent reduction of the *linear algebra* for elliptic curves. No new BSD case or PR is claimed.

## What suffices

Base change to split CM is harmless for multiplicities. Replace P by PM and inflate, where M is the CM quadratic field. If M is missing downstairs, tensoring by the quadratic character of FM/F preserves both multiplicities and L-functions. On points multiply by a nonzero trace-zero CM endomorphism after clearing denominators. On the two CM lines the same endomorphism gives the intertwiner, including inertia. Induction after restriction to FM thus doubles both quantities. Over a split base use cyclic induction as in G §5. On J the map to circle times cyclic H is onto, since the connected circle lies over the trivial finite label. No stabilizer of a conjugate embedding pair is used below.

The direction input for a nonreal pair can be weakened to an independent list v_i, i=1,…,4b, in a real inner product space with commuting left quaternions, right circle, and orthogonal H-action T. Here b is the analytic order of the **full elliptic twist** by χ. Write c=Re χ and s=Im χ. Assume

    ∑ᵢ ⟨T_g v_i,v_i⟩ = m c(g)          for each g.

No invariance of the span is required. Subtract 2c(g)v_i from (T_g+T_{−g})v_i. The sum of squares of these defects is

    (2+4c(g)²)m + 2m c(2g) − 8m c(g)² = 0.

The trace at a generator alone would fail, for instance with the sum of the trivial and sign characters of C4. The space D of simultaneous solutions contains the list. With L,R the two i-actions and J left j, put U={x∈D : Lx=Rx}. Then D=U+JU by splitting at −LR, so dim U≥2b. On D,

    ⟨T_g x,x⟩ = c(g)‖x‖²,
    s(u)T_g x = s(g)T_u x + (s(u)c(g)−s(g)c(u))x.

For the latter formula the difference pairs to zero with every orbit vector, including all its own terms. Choose u with s(u)≠0. At each step orthogonality to x,T_u x for each earlier x costs at most two dimensions. This yields b vectors of U with full Gram law δ_ij c(g−h), precisely the nonreal rows in G §3. At a field use H trivial and b half the order, so one gets 2b orthonormal axes directly. In G §4 the calibration on each row only needs the unit circle and the quartets of left unit multiples.

## Possible direct chart for the missing input, unverified

Use the two complex convolution factors on J with characters γχ and γ barχ (γ the connected scalar on the distinguished embedding). Multiply the real scalar product by 2[K:J] and extend by zero. Haar orthogonality gives the ordinary star algebra C ⊕ C. On its diagonal the returning correlation is 4 Re γ(C) Re χ(π(C)) before counting returning starts, hence G's energy b|z|². In the two factors the invariant weights need not coincide. If they are b₊,b₋ with sum b, use width b₊X₊+b₋X₋ on real diagonals and candidate pivot det(C₊)^b₊ det(C₋)^b₋. On common diagonals use just the ordinary complex determinant to exponent b. For additional finite lifts with phases η_i, the two columns with entries (x_i η_i,x_i barη_i) and (x_i barη_i,x_i η_i) have **average outer product** in the diagonal algebra, the sum of the outer products of cx,sx. This is the identity needed for the two opposite tests in Chandler [25464126](https://doi.org/10.5281/zenodo.25464126) §7.4. A proof along this route would still have to verify the weighted volume/exit comparison and the full passage to 4b marks from complex probes. No such realization is part of these Lean files.

## Checks

Scratch15/CMTrace.lean uses Core's OrthogonalCharacterPairing.ofZModPrimitiveRoot and proves the sum-of-squares implication. CMHalf, CMAxes, CMFrame prove both extractions, including non-invariant compressions. CMCheck prints just propext, Classical.choice, Quot.sound for nine declarations. cmtrace15.py passes 900 numerical mixed-weight, outer product and compressed rotation trials. These tests do not produce the input arithmetic diagrams.
