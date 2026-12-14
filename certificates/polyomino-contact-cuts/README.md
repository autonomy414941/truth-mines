# Upper bound 4.235 for Klarner's polyomino growth constant

## Theorem

Let $a_n$ count fixed (edge-connected, up to translation) square-lattice polyominoes of area $n$. Then

$$
\lambda_2 = \lim_{n \to \infty} a_n^{1/n} < \frac{847}{200} = 4.235.
$$

## Proof reduction

1. **Lattice cut grammar (`grammar.json.gz`).** Every state specifies a finite nonempty occupied footprint $O$ and a disjoint set $H$ of forbidden empty cells, representing connected completions $X \supseteq O$ avoiding $H$ weighted by $z^{|X|}$. Each derivation tree branches on undecided sites, closes footprints whose vertex boundary lies in $H$, peels a connected block, or cuts out a block $D \subseteq O$ into disjoint connected seeded groups $G_i$ with reserved boundary attachments $T_i$.
2. **Compatible-pair contact inequality.** When growing a selected ordered pair of child pieces $(i, j)$ in sequence, if the first piece occupies a pivot cell $p_\ell$, then the second piece must avoid $Q(p_\ell) = (\{p_\ell\} \cup N(p_\ell)) \setminus (G_j \cup T_j)$ because any cell adjacent to $p_\ell$ would already have been absorbed into piece $i$ before piece $j$ began. With upper bounds $A, B$ on the unrestricted pieces, $a_\ell$ on piece $i$ avoiding $\{p_1,\dots,p_\ell\}$, and $b_\ell$ on piece $j$ avoiding $Q(p_\ell)$, setting $h_0 = 0$, $h_\ell = \max(h_{\ell-1}, \min(B, b_\ell))$, $u_0 = A$, $u_\ell = \min(u_{\ell-1}, a_\ell)$ yields the upper bound $\sum_{\ell=1}^k (h_\ell - h_{\ell-1}) u_{\ell-1} + (B - h_k) u_k$ on compatible pairs.
3. **Exact integer supersolution replay.** Each of the 289,881 rows in `states.tsv.gz` carries a positive normalized integer weight $y_s$ (scale $10^{12}$). Every direct placement (`placements.xz`) and restricted pivot placement (`contacts.xz`) maps a catalogue state onto the required occupied footprint via one of the 8 lattice isometries while keeping all forbidden cells within the available bans. Clearing a common denominator at $z = 200/847$, `verify_contacts.py` verifies all 289,881 strict majorant inequalities (6,403,277 monomials, 15,362,726 direct placements, 2,175,518 coupled contact terms with 5,363,232 pivots). By induction on the area cutoff $M$ and weight ordering, $\sum_{n \ge 1} a_n z^n \le w_{\mathrm{root}}$; strictness persists at some $z' > 200/847$, proving $\lambda_2 \le 1/z' < 847/200$.

## Verification

Standard-library Python 3 only:

```sh
python3 -E -B -O verify_contacts.py
```

Or via the unified runner from the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/polyomino-contact-cuts --tier all
```

## Files

- `verify_contacts.py` — self-contained exact integer replay verifier and built-in negative controls.
- `grammar.json.gz` — base patterns and local cut derivation trees.
- `states.tsv.gz` — 289,881 catalogue states with normalized integer weights and extra bans.
- `placements.xz` — packed little-endian `uint32` direct placement codes.
- `contacts.xz` — packed contact-pair tags, pivot coordinates, and restricted placement codes.
- `rate.txt` — claimed rational growth bound numerator and denominator (`847 200`).
- `manifest.toml` — certificate manifest (`schema_version = 1`).
