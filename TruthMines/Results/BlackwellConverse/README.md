# An exponential converse for Blackwell's binary multiplying channel

In each use, both terminals choose a bit and observe their AND. Each choice can
depend on the terminal's own message and all earlier outputs. For independent
uniform messages on nonempty finite sets $A,B$, write $P_s$ for the probability
that **both** terminals correctly recover the other's message.

[Solution.lean](Solution.lean) (via [Capacity.lean](Capacity.lean), specified in [Statement.lean](Statement.lean)) proves `blackwell_exponential_converse` in the
[existing feedback code model](../../Core/InformationTheory/BinaryMultiplyingChannel.lean).
For every $n$-use code and $0\le\gamma\le 1$,

$$
\log_2 |A|+\log_2 |B|\ge 2n(0.639083+\gamma)
\quad\Longrightarrow\quad
P_s\le \exp(-n\gamma^2/1024).
$$

Thus the symmetric capacity is at most **0.639083 bits per use**.
[Solution.lean](Solution.lean) proves that it is strictly below the
Hekstra–Willems adaptive parallel-channel bound, answering the
[Agentic Information Theory question](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html)
in the negative. The exact value in
[AIM problem 135](https://github.com/MColbrook/AIM/blob/main/problems/135-binary-multiplying-two-way-capacity.md)
remains open. The repository's [achievable rate](../BinaryMultiplyingChannel/README.md)
is 0.631837.

## Comparison with previous bounds

- [Schalkwijk (1985), §§III–IV, especially p. 187](https://kivi.nl/_Resources/Persistent/2/d/e/f/2def48b7375f4e0c4ede08a1eb06aa5aa79e4293/NERG%201985%20Deel%2050%20nr.%2005.pdf#page=37)
  already compared input and output uncertainty and printed **.63908**
  in a corollary. He left the reduction from arbitrary matrices to two rows
  and two columns to the reader, and described a graphical convex-hull
  calculation. We credit that numerical prediction. Our proof gives the
  explicit finite-block success bound above for arbitrary histories, bypassing
  both the cardinality assertion and the numerical maximization. We do not
  assert the rounded-down inequality $C\le 0.639080$.
- The same paper's stronger claim of optimality of the 1983 strategy was
  overtaken by better strategies. [Bloemen (1996), §§6.1 and 6.4](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf)
  cites the 1985 paper, discusses that failure and reports 0.64891
  (Zhang–Berger–Schalkwijk) and 0.64628 (Hekstra–Willems) in Table 6.3.
  The [WIC survey (2004), pp. 27–28](https://www.w-i-c.org/proceedings/WICJubileeBook2004.pdf#page=34)
  also identifies 0.64628 as the tightest upper bound. The current question
  linked above uses that same benchmark.
- We compare directly to the four-term functional of the question.
  With the auxiliary output labeled zero on $(1,0)$ and one on $(0,1)$,
  its zero probability at $(0,0)$ is $a(1-b)/((1-a)b+a(1-b))$.
  The equally weighted product components $(6/7,1/2)$ and $(1/2,6/7)$
  already give at least 0.6404. Lean checks the entropy lower estimates by
  integer powers. No decimal evaluation of the supremum is needed.

## Predicting from each local history

Condition on both input histories and the common output history up to a
given use. The compatible messages form a Cartesian product. Indeed, once
the old outputs are fixed, consistency with each input history tests only
the corresponding message. Thus the next bits are independent Bernoulli
with parameters $x,y$. The value of $x$ is determined by the first
terminal's local history alone, and similarly for $y$.

Use natural logarithms. A pair of losses $P=(P_0,P_1)$ satisfies
$e^{-P_0}+e^{-P_1}\le1$. Write $L(x,P)=(1-x)P_0+xP_1$. Each terminal with
parameter $x$ predicts its own bit with $P_x$ and, when sending one, the
other bit with $Q_x$. When sending zero its output is certain and costs
nothing. Assign weight $w=0.0823098$ to own losses and $1-w$ to receiving
losses. The expected total charge in a use is

$$
w\big[L(x,P_x)+L(y,P_y)\big]+
(1-w)\big[x L(y,Q_x)+y L(x,Q_y)\big].
$$

The key is that both predictions at one terminal use **the same local
parameter**, even when input histories are strongly correlated. We bound
this expression by $K=0.88595715$ nats on the whole square.

[Certificate.lean](Certificate.lean) supplies a table with 57 intervals.
On each interval $[l,r]$ hold $P_x$ fixed and interpolate $xQ_x$ linearly
between $lQ_l$ and $rQ_r$. For $x>0$, dividing by $x$ gives a convex
combination of valid losses. At zero use the left endpoint.
The total expected charge is affine in each variable separately on every
resulting rectangle. [Loss.lean](Loss.lean) and [Table.lean](Table.lean)
reduce the bound to the four corners, checking both choices at shared
endpoints. [Kraft.lean](Kraft.lean) certifies the exponential inequalities
for the losses by rounding down repeated squares starting at
$1+z/2^{48}$ to lower-bound $e^z$. All table checks use kernel reduction.

## From one step to the whole code

Let $U_A$ be the sum of own losses at the first terminal and $V_B$ the
sum of receiving losses at the second. For each fixed second message,
on the set of correctly decoded first messages,

$$
\sum_a e^{-U_A}\le1,\qquad \sum_a e^{-V_B}\le1.
$$

For the first sum, the first input sequence determines the common outputs
given the fixed message. For the second, the receiver predicts the common
outputs directly. In either case distinct correct messages require distinct
paths. [Paths.lean](Paths.lean) proves these statements by induction,
including uses when the receiver sends zero. The same holds in reverse.
Put $D_A=wU_A+(1-w)V_B$ and define $D_B$ by reversal. By convexity,
$\mathbb E[\mathbf1_{\rm success}|A|e^{-D_A}]\le1$ and likewise for $B$.

Write $D=D_A+D_B$. The charge $Z$ in a single use lies in $[0,16]$.
For $0\le16\delta\le1$, we have
$e^{\delta Z}\le1+\delta Z+(16\delta)^2$.
[Moment.lean](Moment.lean) and [Protocols.lean](Protocols.lean) iterate
this on the history rectangles, giving
$\mathbb E e^{\delta D}\le e^{nc}$ with $c=\delta K+(16\delta)^2$.

Finally combine the exponents $\ln|A|-D_A$, $\ln|B|-D_B$ and
$\delta D-nc$ on successful pairs with weights proportional to
$\delta,\delta,1$. Convexity cancels both losses and
[Success.lean](Success.lean) gives

$$
P_s\le\exp\left(\frac{nc-\delta(\ln|A|+\ln|B|)}{1+2\delta}\right).
$$

Take $\delta=\gamma/512$. The result holds for every deterministic
feedback code. Independent randomization also obeys it by fixing all
random tapes and averaging.
