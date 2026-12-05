# Verification and review

## Reproduction

Run the two commands in this directory with Python 3. Both use only the standard library and integer or rational arithmetic, and raise exceptions on failed checks, including under optimization.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

## Author's verifier

`verify.py` passes 111 checks with its default bounds in about seven seconds.

- It compares Jacobi's identity with the expansion of \(\prod_m(1-q^m)^3\) up to degree 1500.
- For \(n\le40\) and \(1\le m\le1500\), it checks the coefficient facts of Section 3: \(b_n(m)=0\) below \(T_{n+1}\), \(b_n(T_{n+1})=2n+3\), and \(b_n(m)>0\) from \(T_{n+1}\) on.
- For \(n\le30\), it counts the zeros of \(f_n\) in \((0,1)\) and in \((1,\infty)\) by Descartes' rule of signs on \((x+1)^d f(1/(x+1))\) with dyadic bisection, and checks \(f_n(1)=(-1)^n(n+1)\). A count of zero or one sign variation is exact and certifies a simple zero. A bisection point that is a zero, or a depth limit, makes the check fail instead of guessing.
- For odd \(n\le29\), it certifies \(f_n'<0\) on \([0,1]\) by the same counter applied to \(f_n'\), together with the signs at the end points.
- For odd \(n\le27\), it brackets \(q_n\) between consecutive multiples of \(2^{-64}\). It checks \(f_{n+2}>0\) at the upper end of the bracket, which gives \(q_n<q_{n+2}\), and checks the bound \(q_n^n\le(2n-1)/(2n+1)\) at the same point. At \(n=1\) the bound is attained, by \(q_1=1/3\).
- Eleven control checks run the same code on altered inputs and known polynomials. The zero counter must find two simple zeros \(10^{-9}\) apart and refuse to certify a double zero. Each of the following must fail the corresponding check: Jacobi's identity without signs, a weight \(8\) in place of \(7\), an all-positive partial sum, a partial sum with two zeros planted in \((0,1)\), an even partial sum tested for monotonicity, the order of \(q_3\) and \(q_5\) tested from the wrong side, and the bound \(q_3^3\le1/7\).

On a separate machine, the final program with bounds `2000 60 60` passed 191 checks in about three minutes. These are the coefficient facts for \(n\le60\) to degree 2000, the zero counts for \(n\le60\), monotonicity for odd \(n\le59\) and the location checks for odd \(n\le57\). An earlier version, without the monotonicity and location checks, passed its zero counts for \(n\le80\).

Deliberate mutations of the program were run under optimized Python with bounds \(300,12,16\). Each failed at the intended check:

- changing the weight \(7\) to \(8\) in the partial sums;
- expecting the opposite parity of the zero count;
- accepting two sign variations as one zero;
- expecting \(2n+1\) as the first coefficient of \(B_n\);
- requiring monotonicity for even \(n\);
- testing \(q_n<q_{n+2}\) at the lower end of the bracket;
- tightening the bound on \(q_3^3\) to \(1/7\).

An earlier draft checked the bound on \(q_n^n\) at the lower end of the bracket, which does not certify it. A mutation run exposed this, and Gemini's review found it independently. The check now uses the upper end, with \(n=1\) treated exactly, and a control check confirms that it rejects a bound that is too small.

## Independent verifier

A separate Claude Opus 5.5 session wrote `independent.py` from the statement of the conjecture and of Guo and Zeng's Conjecture 6.4. It had no access to the manuscript, the author's verifier or the web. The only edit to its program lowered the three root-counting bounds so that the default run takes about five seconds. With its original bounds, it passed 16196 checks in 28 CPU seconds on a separate machine.

- It counts the zeros of \(f_n\) in \((0,1)\) and \((1,\infty)\) for \(n\le64\) with its own Descartes bisection on integer polynomials. That code counts zeros at bisection points with their multiplicity.
- It confirms the counts with Sturm sequences over the integers: for \(f_n\) in \(q\) up to \(n=22\), and for \(p_n\) in \(z\), without the reduction, up to \(n=18\). In \(q\), a second Sturm sequence for \(\gcd(f_n,f_n')\) excludes multiple positive zeros. For odd \(n\), the Sturm count inside each Descartes isolating interval is one.
- It computes \(t(m)\) from the divisor-sum recurrence \(mt(m)=3\sum_k\sigma(k)t(m-k)\), compares it with the product expansion and with Jacobi's identity, and checks Guo and Zeng's inequality with its strict part for \(n\le20\), \(m\le400\). The sum vanishes in exactly the 1750 cells with \(m<T_{n+1}\), as Jacobi's identity predicts.
- Its controls require specific failures. These cover two zeros in \((0,1)\), double zeros at dyadic and non-dyadic points, squares of partial sums, zeros at \(q=1\) and beyond it, unsigned partial sums, swapped parity, each single weight \(2j+1\) raised to \(2j+3\) for \(j<20\), strictness demanded from \(T_n\), and 2- or 4-colored partitions.

The session also ran twelve mutations of the program by hand; each failed at the intended check. It reports that the odd zero \(q_n\) lies in \((3/4,1)\) for \(9\le n\le63\), and that \(f_n(1+x)\) had no sign variation in its coefficients for any \(n\le64\).

## Blind rederivation

A Claude Opus 5.5 session received only the conjecture as stated on the AimPL page. It had no manuscript, no code and no tools. It proved the full conjecture using only Jacobi's identity. It compared consecutive terms through the ratios \(r_k\) and \(\rho_k\), split each case by the sign of \(r_{n-1}-1\) or \(\rho_{n-1}-1\), and compared the tail with \(F\) or \(qF'\). It also derived the bound \(q_n^n\le(2n-1)/(2n+1)\), the monotonicity \(q_n<q_{n+2}\), and \(q_n\to1\). Section 2 of the manuscript follows this argument. The author checked each step, and the verifier checks the resulting finite statements. The session also sketched an asymptotic formula \(-\log q_n=\pi/n+O(\log n/n^2)\) from the modular transformation of the Dedekind eta function. The manuscript does not use or claim it.

The author's own proof is the one in Section 3, through the coefficient inequality of Guo and Zeng.

## External reviews

GPT, run through Codex, and Gemini each reviewed a draft of the Section 3 proof and the verifier. Both returned CORRECT. They asked to reject verifier arguments that make a check empty, to report wrong argument counts, and to clarify one failure message. These changes were made.

A GPT referee then reviewed the full manuscript with Section 3 as the only proof, together with the verifier and the search record. It checked the primary sources, including page 3 of the AIM report, Conjecture 6.4 of Guo and Zeng, Corollary 1.2 of He, Ji and Zang with \(a=-n-1\), \(b=n\), the role of Yee's paper, and equation (1.4) and Theorem 1.2 of Ding and Sun. Its verdict was MINOR REVISION. The revision justifies the positivity of the infinite product, words the novelty claim relative to the 2011 report, states the hypotheses of the remark on other theta series, gives the conditions of the floating-point experiment, cites Ding and Sun by name and theorem, renames the control checks, and makes the verifier work at small bounds.

Gemini then reviewed the manuscript with both proofs and the verifier, without tools and before the last revision. It checked every step of Section 2: the monotonicity of the ratios, both alternating-sum facts including the infinite case, the dichotomy, the identity for \(qF'\), the index bookkeeping in both parities, and the location results. It found Sections 1 to 3 correct. Its verdict was MINOR REVISION. Besides the bound check above, it asked for the following changes, which were made:

- state part 2 of the theorem through \(f_n'<0\) and the signs at the end points, since strict decrease alone does not give a simple zero;
- say that \(f_n'=-FB_n'\) holds at the zero in Section 3, not on the whole interval;
- define \(J_k(z,q)\) and give the full reference for Ding and Sun;
- state the index ranges of \(r_k\) and \(\rho_k\), and make the summary line of the verifier list the exact ranges.

## Literature search

The [prior-art record](prior-work.md) is the unedited output of the ten-venue search, with all ten venues answering and no hits. Searches of arXiv for the papers of Vishnyakova, of OpenAlex and of the web turned up no proof of the odd case after the 2011 workshop report. The AimPL page carries no remark on the conjecture. The literature on truncated theta series around Guo and Zeng, Mao, He, Ji and Zang, Wang and Yee, and Ding and Sun proves coefficient inequalities and does not discuss real zeros. Zhou's 2026 preprint on tails of Jacobi theta series is in the same direction.
