# Amicable Hadamard matrices of order 36 (exploratory, not for merge)

This is search code backing the board card `amicable-hadamard-36`. No construction or Lean claim is made. The scripts need Python 3 with numpy and scipy; `compress.py` and `filt9f.py` also need python-sat for some helpers.

**Problem.** An amicable pair is a skew-Hadamard M = I + S and a symmetric Hadamard N with M Nᵀ symmetric. Equivalently, SN = −NS, which is linear in N for fixed M. Order 36 is the smallest open order in the census arXiv:2612.12658 (Table 3, Problem 5).

## Files
- `partner.py`:
  - GS quadruples over Z_v (a₁ skew-type), with the Goethals–Seidel array `gs`;
  - a direct SAT encoding of the partner problem. It is slow beyond order 12.
- `typed.py`: parametrisation of symmetric N as a 4×4 array of circulant (1) or back-circulant (2) blocks (a "typing").
- `mitm.py`: exact rational nullspace of SN + NS = 0 inside a typing, then a meet-in-the-middle join over ±1 parameters with exact integer keys. Every hit is verified exactly.
- `run_mitm.py`: random GS matrices over Z_v against fixed typing lists.
  - `pri` / `pri2` select the six typings that carried every order-28 partner found.
- `alltyp.py`: one matrix against all 1024 typings.
- `gsg.py`: the same pipeline over any abelian group (`9`, `3x3`, `7`, ...).
- `prop.py`, `filt9f.py`: the structural property (one of a₂..a₄ is shift-symmetric, the other two are equivalent) and its exact count over all Z_9 GS quadruples (0 of 2,834,352).
- `quot.py`: 4×4 block-sum (quotient) feasibility per v.
- `compress.py`, `compress2.py`: the Z_9 → Z_3 compressed problem (entries ±1, ±3).
- `lift.py`: Z_9 matrices whose compression is live, searched in the live typing.
- `szek.py`: Szekeres pairs (skew-type a, symmetric b, PAF sum −2) in Z_l. There are none at l = 17.

## Validation
Partners are found and verified exactly at:
- order 12 (3/3);
- order 20 (4/4);
- order 28 (28/30 random GS matrices; the generic group code agrees on Z_7).
- `bord7.py b v nsol timeout`: SAT search for a bordered skew-Hadamard matrix of order 1 + b·v, M = [[1, 1ᵀ], [−1, I + S]], where S is a b×b array of Z_v circulants. This is the case of a skew automorphism with b regular orbits on the core.
  - Validation: Paley cores (1,7), (1,11), (1,19) are found, and so is the GF(27) translation structure (9,3) at order 28.
  - At order 36, (5,7) is UNSAT (CaDiCaL, about 35 s; no DRAT proof kept).
- `bord_sb.py b v nsol timeout`: `bord7.py` plus sound symmetry breaking. Each s_0j (j ≥ 1) is lex-max among its rotations, and the codes of s_01, …, s_0(b−1) are non-increasing.
  - At order 36, (7,5) is UNSAT in 58 s, with a DRAT proof checked by drat-trim; (5,7) is likewise UNSAT and DRAT-verified.
  - The Paley-28 positive case (9,3) stays SAT.
- `bordf.py f b p timeout [sb]`: the general census encoder for a skew automorphism of prime order p with f fixed points and b regular orbits (f + bp = n).
  - Positive controls match Paley theory: (2,2,5) and (0,4,3) at order 12, (2,6,3) and (0,4,5) at order 20, (1,9,3) and (4,8,3) at order 28. The negative control (3,3,3) at order 12 is UNSAT.
  - At order 36, every p ≥ 5 case and every p = 3 case with f ≥ 3 is UNSAT, with DRAT proofs checked by drat-trim (drat-trim prints its verdict after a carriage return). Cases with f ≥ 19 fail parity outright.
  - (0,12,3) is SAT; the matrix is saved by the script.
- `partner3.py`: dimensions of the order-3-invariant partner subspaces for that matrix (102–126).
