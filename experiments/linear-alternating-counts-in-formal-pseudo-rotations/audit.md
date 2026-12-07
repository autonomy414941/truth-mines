# Verification

The counting proof applies to all $q\ge1$ and $n\ge11q+4$. One independent read-only referee received the full manuscript and returned **ACCEPT**.

The standard-library verifier replays 100 parameter pairs, including both parities of $n$ and $q$, the stated threshold, and examples farther above it. For each of 11,305 targets it computes the exact maximum matching from the signed input, then checks the pairs supplied by the construction. For the maximum, it counts residues in $\mathbb Z^2/\mathbb Z z$. Opposite classes contribute the minimum of their sizes, and a self-opposite class of size $m$ contributes $\lfloor m/2\rfloor$. Literal subset matching independently checks this calculation on 512 small inputs and on the five targets of the published $q=1$, $n=4$ example.

In every constructed family the left endpoint has maximum exactly $q$. Removing its first second-row partner reduces that maximum to $q-1$. Reinserting the deleted first-row point at the first central index creates a proportional pair. These controls exercise both defining conditions. Run `python3 -E -B -O verify.py` to replay the checks.
