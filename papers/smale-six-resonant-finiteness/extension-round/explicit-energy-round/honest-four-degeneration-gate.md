# Quantitative degeneration gate for the remaining honest four side

Assume the physical good-pole hypotheses and maximum light mass
epsilon <= 2^-24. Let the honest four-side energy be U4; the
opposite signed binary has modulus below 41/100 by the explicit
small-block lemma, so |U4|>59/100. There is always at least one
fixed unit on the four side. A light-incident edge means either
a heavy/light or a light/light edge within that side.

In any such signed honest four-block at least one of these
conditions holds:

1. A light-incident signed distance satisfies
   |r_ij| < 100 m_i m_j.
2. Both fixed masses (a,b)=(1,1/4) are on the four side, and
   one of its two lights k satisfies, with
   H_k=max(1, |r_1k|, |r_2k|) and L_k=min(|r_1k|, |r_2k|),

       L_k^3 <= (8/3) m_k H_k^2.

Claim 1 is equivalent to finding a light-incident edge with
potential modulus >1/100. Without such an edge, the total modulus
of light-incident potential is at most 6/100 in a one-fixed-mass
block and 5/100 in a two-fixed-mass block. One fixed mass is
therefore impossible. With two, |ab/r_12|>54/100, so |r_12|<1/2.

In the complexified Euclidean bilinear form, take the difference
of the heavy force rows and dot with their separation vector.
With r=r_12, and without dividing by any coordinate, the exact
formula is

    r^2-(a+b)/r
      = (1/2) sum_{k=3,4} m_k [
          (r^2+r_1k^2-r_2k^2)/r_1k^3
        + (r^2+r_2k^2-r_1k^2)/r_2k^3 ].

This follows from the polarization identity for squared distances,
and the signs of the odd cubes are unchanged. The left side has
modulus >(5/4)/(1/2)-(1/2)^2=9/4. The right side is bounded by
3 sum_k m_k H_k^2/L_k^3, because |r|<1/2 and H_k>=1. There
are two lights, so at least one summand is >3/8. This proves (2).

In particular not all light-incident signed distances can lie in
[epsilon^(1/6),epsilon^(-1/6)]. Put delta=epsilon^(1/6)<=1/16.
Case 1 fails because 100 epsilon < delta (m_i m_j<=epsilon).
In case 2, if both relevant distances are in the interval,
m_k H_k^2/L_k^3 <= epsilon delta^(-5)=delta<=1/16,
contrary to the lower bound 3/8. No quantitative conclusion
for partial four-sides is claimed here; the full pointwise
force rows are essential.

This is a necessary degeneration condition at a four-side pole,
not an estimate on a physical configuration itself, a list of
asymptotic branches, or a lower bound on the common threshold.
