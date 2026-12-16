# A denominator-eight local extreme with six optimal equally weighted states

Use three ports 0,1,2 and prescribed matching 34,56,78. The following
residual coordinates are shown as eighths, all others zero:

    02:4, 04:3, 07:1, 13:5, 15:3, 26:2, 28:2, 35:3, 47:5, 57:2, 68:6.

Every residual degree is one. In the full cut-constrained nine-slot
polytope it is an extreme, as the degree and tight cut rows have rank
11 on its 11 positive coordinates; all local cuts pass. The following
states use the displayed edge order followed by 34,56,78:

    even port 0 : 10110001001211, 11010000211111
    even port 1 : 01011012001112, 01011010001112
    even port 2 : 10001100211221, 10010100101121

The six states are equally weighted, connected, spanning, and satisfy
the prescribed-odd-port condition. The aggregate loads are bounded by
8x. On each prescribed unit edge use the robust charge two in every
even state and one in odd states; the aggregate budget still holds,
so arbitrary unit subdivision is allowed.

For any equally weighted local law with k states per even port,
connectivity and parity imply degree at least 4k across the 3k states
at each port. The edge-coordinate caps also sum to 4k at each port,
forcing saturation. Edge 07 therefore has aggregate multiplicity
4k/8, which requires even k. Six equally weighted states are optimal.
This does not assert that a non-uniform law requires six distinct
states, nor does it settle the full real nine-slot polytope. Replay
with Python standard library only via the pinned full nine-slot verifier in this family.
