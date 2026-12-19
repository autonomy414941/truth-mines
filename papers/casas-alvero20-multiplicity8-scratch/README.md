# Degree 20: working notes on exact multiplicity eight

Research backup only. This directory is not a complete degree-20 theorem, a
certificate for the valuation case split, a Lean result, or a submission.

The exact-multiplicity-eight normalization uses the prime 19, the unique root
reducing to zero, and the multiplicity-eight witness at 1. In the remaining
mask indexing, bit k-8 selects a unit witness for Hasse derivative k.
The first coefficient g_m in the normalized tail with valuation exactly
one gives the slope 1/(11-m) when the requisite low witnesses are unit.
The shallow m=0 branch and the bit-zero exceptions to m=1 and m=2, plus the
ordinary m=1,2,3 branches, were provisionally excluded. Certificates for
subroutines do not yet establish the main geometric-to-finite reduction.

The m=3 residue profiles are driven by mult8_m3_b_profiles.py and
mult8_m3_a_low.py. For the H8-outer chart, compile mult8_m3_a_all.cpp with
g++ -O2 and -lflint, then run mult8_m3_a_all.py. The specialized exact digit
tests distinguish equal residues of simple roots from possibly distinct
actual roots at repeated residues; see the matching 183, 727, 1127, and
1591 prefixes. In the 1591 test with c=18, the half-digit coefficient has
square 2 after normalizing the last coordinate in the script's chosen order.

For m=4, the H8-inner charts of 399 and 1103 have provisional exclusions.
The all-low-inner charts use a weighted quartic and only two possible lower
ratio vectors, (1,0,0,0) and (1,3,1,18). The 399 condition with all witnesses
inner has one zero-quadratic nontrivial layout; the first nonzero homogeneous
term after merging the actual aliases is cubic and gives slope 1/3.
For 399, the H9-outer/H10-inner chart requires the higher implicit
corank-one and corank-two tests; the corresponding scripts are
mult8_m4_399_cubic.py, mult8_m4_399_null2.py, and
mult8_m4_399_null2_cubic.py.

Open: H8-outer cases of 399 and 1103, masks 287 and 447, and lower root
multiplicities. Some scripts in this backup are exploratory and may print
incomplete cases; they are not an automated proof entry point.
