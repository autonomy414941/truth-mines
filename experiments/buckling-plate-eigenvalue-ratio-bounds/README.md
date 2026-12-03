# Upper bounds for the ratio of the first two eigenvalues of the buckling problem and the clamped plate in the plane

For every nonempty bounded open set Ω of the plane:

- the eigenvalues Λ₁ ≤ Λ₂ ≤ … of the buckling problem Δ²u = −ΛΔu, u ∈ H²₀(Ω), satisfy
  **Λ₂/Λ₁ ≤ 991/500 = 1.982**;
- the eigenvalues Γ₁ ≤ Γ₂ ≤ … of the clamped plate Δ²u = Γu, u ∈ H²₀(Ω), satisfy
  **Γ₂/Γ₁ ≤ 2501/500 = 5.002**.

Status: a computer checked both bounds in exact rational arithmetic. They are not peer reviewed,
and no person has checked the proof.

| | buckling Λ₂/Λ₁ | clamped plate Γ₂/Γ₁ |
| :--- | :--- | :--- |
| Payne, Pólya, Weinberger 1956 | 3 | 9 |
| Hile, Yeh 1984 | 2.5 | 7.103 |
| this directory | 1.982 | 5.002 |
| value for the disk | 1.796 | 4.3311 |

The rows other than ours are quoted from Ashbaugh's survey (arXiv:math/0008087, section 3).
The disk does not give the largest ratio in either problem (Dai, Sun, Zhang, arXiv:2611.13018 and
arXiv:2611.17606), so the best constants are larger than the values for the disk and at most
the bounds of this directory.
[`literature-notes.md`](literature-notes.md) says what was read and what was not, and
[`prior-work.md`](prior-work.md) is the output of the search tool of this repository.

## Check the bounds

```sh
python3 verify_bounds.py certificates.json.gz
```

The script needs only the Python standard library and takes about ten seconds. It also accepts
the uncompressed `.json` file, and it rejects under `python -O` as well. A JSON number in place
of a string, a repeated key and a missing or unknown key are rejected. Expected output:

```
buckling: 35 cells checked
buckling: lambda_2/lambda_1 <= 991/500 = 1.982000 on every nonempty bounded open set of the plane
plate: 16 cells checked
plate: lambda_2/lambda_1 <= 2501/500 = 5.002000 on every nonempty bounded open set of the plane
```

`python3 independent_verify.py certificates.json.gz` runs the second check. It accepts only the
two bounds stated above.

## The proof

Both problems are treated the same way. Write a(f, g) = ∫ Δf Δg, and b(f, g) = ∫ ∇f·∇g for the
buckling problem, b(f, g) = ∫ f g for the plate. All integrals are over Ω and all functions are
real. The eigenvalues are those of a with respect to b on H²₀(Ω), the closure in H² of the smooth
functions with compact support in Ω. Call them λ₁ ≤ λ₂ ≤ …, and fix t > 1.

1. **First eigenfunction.** Let u be an eigenfunction for λ₁: a(u, f) = λ₁ b(u, f) for every f
   in H²₀(Ω). Nothing else about u is used. Its sign may change, and λ₁ may be a multiple
   eigenvalue.

2. **Normalisation.** A dilation of Ω multiplies all eigenvalues by the same factor. Dilate, scale
   u, translate and rotate so that

   λ₁ = L,  b(u, u) = 1,  b(xu, u) = b(yu, u) = 0,  b((x² − y²)u, u) = 0,

   with L = 15 for the buckling problem and L = 100 for the plate. Moving the origin of the
   coordinates to the point (p, q) changes b(xu, u) by −p and b(yu, u) by −q, because b(u, u) = 1.
   A rotation about the origin then turns the pair
   (b((x² − y²)u, u), b(2xyu, u)) through twice its angle and keeps b(xu, u) = b(yu, u) = 0.

3. **Moments.** The unknowns are the numbers ∫ xⁱ yʲ ∂^β u ∂^δ u with ∂^β and ∂^δ of order at most
   2 and i + j ≤ 4. They are finite because u is in H² and Ω is bounded.

4. **Identities for every function of H²₀(Ω).** For a polynomial P:

   - ∫ ∂ₖ(P ∂^β u ∂^δ u) = 0 for ∂^β, ∂^δ of order at most 1 and k = x, y;
   - ∫ [∂ₓ(P w u_yy) − ∂_y(P w u_xy)] = 0 and the same with x and y exchanged, for w = u, uₓ, u_y.
     Written out, the two terms with a third derivative cancel.

   Written out, each identity is linear in the moments. It holds for smooth u with compact support
   in Ω, because the integrand is then a derivative of a function with compact support. Every term
   is continuous in the H² norm, so it holds on H²₀(Ω). No boundary term appears, and no
   regularity of the boundary is used.

5. **The equation.** For a polynomial P the function Pu is in H²₀(Ω), so a(u, Pu) = L b(u, Pu).
   This is used for the monomials P of degree at most 4. No test function other than Pu is used.

6. **Positivity.** The Gram matrix in L²(Ω) of the functions xⁱ yʲ ∂^β u (i + j ≤ 2, order of ∂^β
   at most 2) is positive semidefinite. Its entries are moments. For the buckling problem the
   functions xⁱ yʲ u of the top degree, i + j = 2, are left out; the rest is a principal submatrix.

7. **Rayleigh–Ritz.** For every w in H²₀(Ω) with b(w, u) = 0, a(w, w) ≥ λ₂ b(w, w). This holds
   also when λ₁ is multiple. Suppose λ₂ > tλ₁. Then a(w, w) − tL b(w, w) ≥ 0 for all such w.
   By step 2, xu, yu and (x² − y²)u are such w. Put κ = b(r²u, u) with r² = x² + y², and let
   |κ − k₀| ≤ h. Then w = (r² − k₀)u − du with d = κ − k₀ is such a w, and a direct computation
   with a(u, f) = L b(u, f) gives, for φ = (r² − k₀)u,

   a(w, w) − tL b(w, w) = a(φ, φ) − tL b(φ, φ) + (t − 1) L d²,

   while the mixed terms of w with xu, yu, (x² − y²)u equal those of φ. Since d² ≤ h², the matrix
   of a/L − t b on xu, yu, (x² − y²)u, φ, with (t − 1)h² added to the last diagonal entry, is
   positive semidefinite. Its entries are linear in the moments, up to the constant (t − 1)h².

8. **Cells.** The real line of κ is cut into cells. In a cell k₀ − h ≤ κ ≤ k₀ + h the moments of u
   satisfy steps 4 to 7 and the two inequalities of the cell. In the two end cells, κ ≤ hi with
   no lower end and κ ≥ lo with no upper end, the same holds with the functions xu, yu alone in
   step 7, weights of degree at most 2 in steps 3 to 5, i + j ≤ 1 in step 6 (for the buckling
   problem without xu and yu, the functions of the top degree), no condition on
   b((x² − y²)u, u), and one inequality.

9. **Certificates.** For every cell the file holds positive definite matrices Z₁, Z₂, numbers
   ν ≥ 0 and numbers μ with

   ⟨Z₁, Gram matrix⟩ + ⟨Z₂, Rayleigh–Ritz matrix⟩ + Σ ν·(cell inequalities) + Σ μ·(equalities) = −c

   identically in the moments, with a constant c > 0. The equalities are the identities of step 4,
   the equations of step 5 and the normalisations of step 2, each written as a form that vanishes
   at the moments of u. The left side is nonnegative at the moments of u, so no u has its κ in
   that cell. The cells cover the line, so λ₂ > tλ₁ is impossible.

`verify_bounds.py` rebuilds every identity and matrix from these definitions and checks, with
`fractions.Fraction`, that each Z is symmetric and positive definite, each ν is nonnegative, the
combination is the constant −c with c > 0, and the cells leave no gap.

## Checks by other models

- GPT (gpt-6.2-sol, reasoning effort high) wrote `independent_verify.py` from this file, without
  importing the other modules, and ran it on all 51 cells. It reports that it read the other
  modules and the certificate file for three points of the format that this file then left open:
  which functions the end cells of the buckling problem leave out, the order and sign of the
  exchanged identities, and the shape of `nu`. This file now states all three. It compared the 43,082 forms that its
  code and `ratio_system.py` build for those cells and found them equal. It made twelve damaged
  copies of the certificate file. Both checks reject all twelve; `verify_bounds.py` accepted three
  of them before its reader was made strict, and those three held the same numbers as the true
  file. Its audit of steps 1 to 9 found no gap.
- Gemini (Gemini 4 Neon, Medium) audited steps 1 to 9 and the code by reading alone and found no
  gap.

Both read an earlier state of this directory. The changes made after their reports are the ones
they asked for: the strict reader, exact numbers only in `ratio_system.py`, and wording. Those
changes were not sent back to them for review. After them GPT ran both checks again on the
certificate file, and both passed. The test of the cover was then moved into a function of its
own, `require_cover`, with tests.

## What this relaxation can give

These numbers are floating point values from the search, not proved statements.

- With xu and yu alone and no cells, the same system gives 2.125 for the buckling problem and
  5.640 for the plate. Adding (x² − y²)u gives 5.633 for the plate and nothing for buckling.
- With (r² − k₀)u the largest value over the cells is about 1.9813 for the buckling problem and
  5.0011 for the plate. The certified bounds 1.982 and 5.002 are just above these.
- A larger Gram matrix (weights of degree 3), the condition a(Pu, Pu) ≥ λ₁ b(Pu, Pu), and the
  trial function xyu did not lower the values by more than 0.004.

We do not know how far the bounds are from the best constants. They are close to the least that
this system gave in the floating point tests. Trial functions with further unknown overlaps need
cells in more than one parameter; apart from xyu they were not tried.

## Files

| File | Content |
| :--- | :--- |
| `verify_bounds.py` | The check. Standard library only. |
| `independent_verify.py` | A second check, written by another model (GPT) from this file. Standard library only; it imports none of the other files. |
| `ratio_system.py` | The system of one cell: steps 2 to 8. |
| `moment_forms.py` | Exact algebra of the moments and the identities of step 4. |
| `exact_check.py` | Exact check of one certificate: step 9. |
| `certificates.json.gz` | The cells and their certificates. |
| `pack_certificates.py` | Joins the two outputs of the search into that file. |
| `find_certificates.py` | The search. Needs numpy, scipy and clarabel. Not part of the proof. |
| `known_domains.py` | Floating point sanity check on the disk. Not part of the proof. |
| `test_*.py` | Tests of the above. |

## Format of the certificate file

A JSON object with the keys `buckling` and `plate`. Each holds `lam1` (the number L), `t`, and
`cells`. Every number is a string `p` or `p/q`. A cell holds:

- `lo`, `hi`: the ends of the cell, lo ≤ κ ≤ hi; exactly one is `null` in an end cell.
- `Z`: two matrices, each as the rows of its lower triangle. The first multiplies the Gram matrix
  of the functions xⁱ yʲ ∂^β u in the order of `Model.vectors`: monomials 1, x, y, x², xy, y²
  (1, x, y in an end cell), and for each monomial the derivatives u, uₓ, u_y, u_xx, u_xy, u_yy,
  without the functions that step 6 and step 8 leave out for the buckling problem. The second
  multiplies the
  Rayleigh–Ritz matrix on xu, yu (end cell) or xu, yu, (x² − y²)u, (r² − k₀)u.
- `nu`: an object with the multiplier of `lower` (κ − lo ≥ 0) if the cell has a lower end and
  the multiplier of `upper` (hi − κ ≥ 0) if it has an upper end, and no other key.
- `mu`: the multipliers of the equalities in the order of `Model.eq`. First, for each monomial P
  of degree at most 4 (at most 2 in an end cell) in the order 1, x, y, x², xy, y², …: the identities ∫ ∂ₖ(P ∂^β u ∂^δ u) = 0 for the pairs
  (u, u), (u, uₓ), (u, u_y), (uₓ, uₓ), (uₓ, u_y), (u_y, u_y), each for k = x and then k = y; then
  the identities with w = u, uₓ, u_y, each unexchanged and then exchanged. Then
  a(u, Pu) − L b(u, Pu) for each monomial P in the same order. Then b(xu, u), b(yu, u) and, in a
  cell with two ends, b((x² − y²)u, u). Last, b(u, u) − 1.

## Repeat the search

```sh
python3 find_certificates.py cover buckling 991/500 -3/100 3/10 1/100 buckling.json 4
python3 find_certificates.py cover plate 2501/500 13/100 20/100 1/200 plate.json 4
python3 pack_certificates.py buckling.json plate.json certificates.json.gz
```

Each takes a few minutes on four cores. The search solves a semidefinite program in floating
point, rounds the multipliers to fractions, repairs the rounding error exactly, and keeps a
certificate only if `exact_check.check_point` accepts it.
