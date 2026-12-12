# 3x + 6y = 11z on {1, ..., 2662} with four colours

These files record the run that was meant to show that $\{1,\dots,2662\}$ has no 4-colouring without a
monochromatic solution of $3x+6y=11z$. The [parent README](../../README.md#cube-and-conquer-on-3x6y11z)
says what the run proves and what it rests on. The leaf verdicts in `cert.jsonl` come from
`lrat-check`, which is unsound, so they do not certify the claim; see the
[provenance flaw](../../README.md#provenance-flaw-in-the-leaf-certification).

| File | Content |
| :--- | :--- |
| `tree.txt` | The 2,760 split nodes: the number split on, the cube that leads to the node, and the colours kept. |
| `leaves.txt` | The 4,243 cubes that the solver refuted, one per line, as literals of the CNF. |
| `cert.jsonl` | One line per leaf, in the order of `leaves.txt`: the cube, `"verified": true`, the solver's exit code 20 (unsatisfiable), and the seconds the solver and the checker took. |
| `colouring_2661.txt` | A 4-colouring of $\{1,\dots,2661\}$ without a monochromatic solution: digit $n$ is the colour of $n$. |

The CNF is not stored. From this directory's parent:

```sh
python3 gen.py 3 6 11 2662 > t.txt
python3 cnf.py 3 6 11 4 2662 t.txt f.cnf 3,4,5,9
python3 cnf2.py 3 6 11 4 2662 3,4,5,9 | cmp - f.cnf
md5sum f.cnf      # f06e4db9ccc4ce746bbddd1743c55fb7
cc -O2 -o treecheck treecheck.c
./treecheck f.cnf 4 3-6-11-2662/leaves.txt < 3-6-11-2662/tree.txt      # TREE COVERS
python3 cert_summary.py 3-6-11-2662/leaves.txt 3-6-11-2662/cert.jsonl
python3 check_colouring.py 3 6 11 3-6-11-2662/colouring_2661.txt
```

`cert_summary.py` only reads the recorded verdicts. To check the leaves again, run
`certify.py f.cnf 3-6-11-2662/leaves.txt new.jsonl <workers> <cadical> <lrat-check>`; this takes
about 221 hours summed over the workers (CaDiCaL 3.1.0 and `lrat-check` from drat-trim).

Two audits by other models reran parts of this: Codex gpt-6.2-sol (reasoning effort xhigh) and
Gemini 4 Neon (high) each wrote their own generator of the formula and got the same file, checked
the tree with their own programs, and certified 23 and 25 leaves again, the hardest ones among them.
The other leaves rest on the recorded verdicts. The records were written when `certify.py` required
only the line `c VERIFIED` from `lrat-check`; it now also requires exit status 0, which `lrat-check`
returns exactly when it prints that line.
