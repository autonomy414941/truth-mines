# The square-root test XC. A seven-tenths cosine floor at the stationary action budget

On the full unit lattice \(\mathbb Z^4\), take Wilson stationary SU(2) links at \(S\le12\pi^2/11\). Keep the half-trace conventions of LXXXVIII. We obtain
\[
 D_e<1.17,\quad C_p<4.11,\quad s_p<.30,\qquad
         \Re P_p>7/10,\quad |1-P_p|<\sqrt{3/5},\quad |\Im P_p|<\sqrt{51}/10.
\]
Here \(s_p=1-\Re P_p\), D sums the six actions at a link and C sums the four D's at a square. In particular the remaining interval after LXIX is
\[
                    .086<\max_p|1-P_p|<\sqrt{3/5}.
\]

## 1. Inputs and bounds

Use the three systems of LXXXVII, retaining every depth, mask, comparison and principal minor. The first two rows are independent of one another. Use the input bounds of LXXXVIII throughout these two rows.

| marked object | constraints used | objective | lower bound by integer Gram factors |
|---|---|---|---:|
| arbitrary square | \(s\le.32,\ D\le1.24\) | \(-C_p\) | \(-41073037354223483/10^{16}\) |
| maximal link | \(s\le.32,\ C\le4.36,\ 1.17\le D_e\le1.24\) | patch action | \(54086824093490241/(5\cdot10^{15})\) |
| maximal square | \(D\le1.18,\ C\le4.11,\ .30\le s_p\le .32\) | patch action | \(108269725762783059/10^{16}\) |

Use the first row with the global action ceiling 10.76685. The second row exceeds 10.81736, hence the maximum link total must be below 1.17. In particular we may use 1.18 and the first conclusion in the third row. With all six shells and the quaternionic three-vector comparison at each central corner the lower bound exceeds 10.82697. This contradicts the action ceiling as above. Existence of any requisite positive maximum follows from summability. Use \(|1-P_p|^2=2s_p\) and monotonicity of \(s(2-s)\) through .30 to finish.

## 2. Verification

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `SevenTenths.md` run

    python3 -E -B -O -W error tightsix.py

Use tail for just the three displayed inequalities, with star411.xz, star117.xz and chord30.xz. The comparisons involve no extrapolation with shell number.
