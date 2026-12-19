# Exclude nine-edge type 655 (fixed hinge and one free body)

Author proof, not independently reviewed. Two rigid triples
A,B,C and A,P,Q share A; R is free. Fix the first and put
A at zero. The rotor P,Q has coordinates
(e*b_i,bar(b_i)/e), with b_P,b_Q nonzero distinct. If e
does not vary there are five fixed bodies, excluded. Take
a place where e has a pole. Write S_B=m_P*b_P+m_Q*b_Q.
The position and signed-distance functions throughout
are from the same physical algebraic arc.

## If R is unbounded

If R has poles in both columns, its forces at B,C decay,
as do those of the rotor. Its w centre pole has no balance.
The same is true if it poles in w only, at at least one of
B,C not matching its finite z limit. Thus R poles in z
with finite w limit W. At a B/C row not matching W all
moving terms are regular, so the centre is bounded.
This forces S_B != 0 and z_R~c_R*e, c_R=-S_B/m_R != 0.

If W!=0, R–A diverges. At each of B,C the R force is
bounded, even if that site matches W (its fixed row has
the rotor forces regular and bounded centre). In R's
own row its forces to P,Q also decay unless its leading
z equals that of P or Q. If it does equal one, only that
interaction could drive R's z pole. Their w difference
has nonzero limit; to give the required diverging z
force their z difference must vanish, and then their
w force is of strictly higher growth. No other R force
can balance this in w, contradiction. Hence W=0.

Since the two rotor uncentred inertias are fixed, constant
centred inertia with bounded centre gives z_R*w_R
bounded; thus w_R=O(1/e). Suppose c_w has a nonzero
limit. To balance this in each of the P and Q w rows
both R-P and R-Q distances must vanish, since the
other internal distances are fixed and the exterior
forces decay. In the scaled columns z/e,e*w, the two
rotor limits have distinct z and distinct w; so R's two
coincidences use opposite columns. Its two scaled
coordinates are then nonzero (the selected rotor
coordinates are nonzero), and R-A has a nonzero squared
limit. Sum the P,Q,R w equations with mass weights.
Their mutual forces cancel, their A forces tend to
zero, and all other forces decay. This contradicts
the nonzero c_w limit. Thus c_w tends to zero; bounded
c_z and inertia force the physical centre fixed at A.
At B the leading z,w polar forces vanish separately
and the three pole coefficients have weighted sum zero.
The positive three-coefficient obstruction in the
760 proof applies, contradiction.

## If R is finite

At B,C the polar forces decay, and R, the sole finite
mover there, cannot give a zero force to match a pole
in only one centre column. Thus the centre is bounded,
there are no R zeros at B,C, and S_B=0. In particular
the rotor z coefficients are opposite and proportional
by negative real mass ratio.

If R's w limit is zero and w_R decays more slowly than
1/e, both R–rotor metrics diverge, yet R-A vanishes;
R has an unmatched finite zero force. If w_R=O(1/e),
the R-A z force at A has growth at least e^(3/2)
since R is finite, whereas both rotor fixed-radius
forces are O(e). Also impossible. Hence R's w limit
is nonzero, and both R–rotor metrics diverge.
Now R-A cannot vanish either (sole singular force at
R). At A the leading rotor z terms must cancel,
giving sum m_i*b_i/|b_i|^3=0. Together with S_B=0
this forces equal masses, equal radii and antipodal
positions in that rotor. Its mass-weighted position
sum is then identically zero.

The limit of A,B,C,R is a real four-body central
configuration with centre zero. For the force limit,
the rotor forces on B,C,R vanish, and on A cancel
exactly. Summing the finite four-body limiting forces
says that the limiting centre is the finite four-body
weighted position sum divided by their total mass S,
while the exact centre formula divides that same sum
by M>S. Hence the sum is zero, and because the other
three positions are real and m_R>0 the limiting
position R_0 is also real. The four positions are
distinct by the nonzero distances established above.

Write Delta=R-R_0. The rotor uncentred inertia is
constant and its position sum is zero. The exact
centred inertia identity thus implies
2*m_R*R_0 dot Delta+(m_R-m_R^2/M)*Delta dot Delta=0.
If Delta is not identically zero, its leading vector
is tangent to the circle about A at the nonzero real
R_0, hence a complex scalar times a fixed real vector.
At each of B,C the rotor's weak w force is O(e^(-3/2)).
The derivative of the centre-corrected R force in
direction delta at a fixed site J has the real matrix

    m_R*((r_J^(-3)-1/M)*Id - 3*r_J^(-5)*u_J*u_J^T),

where u_J=R_0-J, r_J=|u_J|. For the real tangent direction
its w component vanishes iff the entire derivative
vanishes. This can happen only when the direction is
orthogonal to u_J and r_J^3=M (the radial eigenvalue is
always negative). If at least one B/C derivative does
not vanish, that site's w row forces
Delta=O(e^(-3/2)); the same bound is immediate for a
constant R. Then its z row cannot balance the
rotor z force at order e^(-1/2): its two opposite
polar coefficients give perpendicular signed phases,
so their sum is nonzero. The centre change and all
finite forces vary by only O(e^(-3/2)).

If both derivatives vanish, B,C,R_0 lie on the line
through A,R_0, with B and C at equal distance
L=M^(1/3) from R_0. Positive masses and the finite
centre zero force B,C on opposite sides of A.
Measure on that line, divide lengths by L, put
t=R_0/L, so B=t-1,C=t+1 and 0<|t|<1. The finite
centre relation gives m_C-m_B=-(S-m_A)*t.
The B and C endpoint force equations are

    m_A/(1-t)^2 + m_R + m_C/4 = M*(1-t),
    m_A/(1+t)^2 + m_R + m_B/4 = M*(1+t).

Subtract and divide by t to get
4*m_A/(1-t^2)^2-(S-m_A)/4=-2M. The left side is
greater than -M/4, contradiction. Thus the finite
R case is impossible as well, excluding 655.
