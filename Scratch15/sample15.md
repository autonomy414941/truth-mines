# Analytic samples normalized by whole Selmer groups

w-4b26, 27 December 2026. Follow-up to radial-selmer-multiplicity.md. Lean scratch on [fork 33ae84c4a](https://github.com/autonomy414941/truth-mines/tree/33ae84c4a79643d15340aa1fa6aecf9d63aebbff/Scratch15). These checks isolate two exact tests for the target. No assertion of convergence on the BSD side is made.

Use a number field F inside ℂ and the actual all-place group Sel_d(W/F) of Core, including the archimedean conditions. For the count and order comparisons assume finiteness of the full Tate–Shafarevich group. Write r for the ℤ-rank, T for the cardinality of rational torsion and A for T·#Sha. For d>0 the Kummer count of Core gives

    d^r ≤ #Sel_d ≤ A d^r,       #Sel_d = A d^r if A divides d.

The lower bound does not require finiteness of Sha. The equality in fact just needs the divisibility with A defined via Nat.card, which forces A≠0 on a nonzero level. In particular the logarithmic slope tends to r on every sequence of levels tending to infinity. The upper constant is sharp at all sufficiently large factorials.

Suppose M is meromorphic at 1. The following are equivalent.

1. The meromorphic order at 1 is r.
2. The sequence #Sel_{n!} M(1+1/n!) tends to a **finite nonzero** complex number.

The limit in case of equality is A times the first nonzero Laurent coefficient. Indeed (2) amounts to sampling M(s)/(s−1)^r along this sequence and multiplying by A. At positive order the sampled quotient tends to zero, and at negative order it tends to infinity in modulus. A change to the value of M at 1 does not matter.

For the next test take M meromorphic at every point of Re s≥1, with the actual Euler product of W on Re s>3/2. Its order at 1 is finite by the identity principle and the nonvanishing of the convergent product. In this case (1) and (2) are also equivalent to the following, for **any fixed prime p**.

3. With d=p^k the discrepancy

       d⁻¹ (M'/M)(1+1/d) − log #Sel_d / log d

   tends to zero as k→∞.

In fact (3) works along any sequence d→∞. It needs no hypothesis that the whole open half-plane is zero-free. For a possibly different analytic branch L on Re s>1 matching the Euler product and zero-free there, the full radial log-derivative limit r for L is likewise equivalent to (2). In comparing the two branches it matters that arbitrary meromorphic functions may take exceptional values on a discrete set. First propagate the **punctured** equality from the Euler region. Then near 1, at the points of the positive ray distinct from 1, M is analytic and the functions and their derivatives agree.

## Verification scope

* Count.lean uses Selmer.card_pointSelmerN and the unconditional lower bound from Core. The groups of base points here are definitionally the affine group of W. Module finiteness is available from the Mordell–Weil development.
* Germ.lean and Transfer.lean give the residue calculation, identify the punctured analytic factor with its nonzero value, and transfer the branch using Core's number-field Euler products.
* Sample.lean and Bridge.lean prove the tests above. AuditLean.lean checked the axioms of 16 selected declarations, including the earlier scalar work. Only propext, Classical.choice and Quot.sound occur. Compiled locally with Lean 4.35.0 against Truth Mines checkout 147e86f6, without a new dependency.
* sample15.gp checks scaling numerically on conductors 389, 5077 and 18496, including rank three and nontrivial rational 2-torsion. It uses the count model d^r·#T[2^∞] for d=2^k with trivial Sha[2], not an independent computation of the full Selmer groups. At k=28 the three ratios to the expected limiting constant in that model differ from 1 by less than 10⁻⁸. For conductor 18496 the log discrepancy itself is still −0.07142858 before removing −log 4/log d. This distinguishes the size of the torsion correction from the analytic discretization error.

The exponent r does not occur in either sampled expression. These equivalences move the problem to convergence, without proving that convergence. They do not formalize the arithmetic-intersection argument or deduce finiteness of Sha. No Result PR.
