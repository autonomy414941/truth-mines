# Building-block (gadget) search for Chvátal's toughness records

Exploratory code for the `chvatal-toughness-records` problem card. Nothing here is a certificate or a claimed theorem.

A gadget is a graph H with a set A of attachment vertices.

- **Cost.** `c(H,A)` is the minimum, over path covers of H, of the number of path ends outside A. A one-vertex path counts its vertex twice.
- **Separator profile.** `f_A(k)` is the minimum |S| such that H − S has at least k components disjoint from A.
- **Asymptotic toughness.** `tau_inf = min_k (c/2 + f_A(k))/k`.

The Bauer–Broersma–Veldman join `K_l ∨ (m copies of H, all attachments pairwise adjacent)` has the following properties:

- It is non-Hamiltonian when m·c > 2l.
- With m = floor(2l/c)+1, its toughness tends to `tau_inf` as l grows.
- It is chordal iff H + clique(A) is chordal.

A gadget with `tau_inf > 9/4` would beat the general record. A chordal gadget with `tau_inf > 7/4` would beat the chordal record.

## Files

- `gadget_search.cpp` is the exhaustive search. It reads graph6 from `geng` on stdin.
  - Arguments: `maxA thr mode`.
  - `mode 0`: H is the input graph and A runs over independent sets of size at most `maxA`.
  - `mode 1`: the input H' is chordal (`geng -T`), A runs over the cliques of H', and H = H' − E(A).
  - It prints every gadget with `tau_inf > thr` and reports counts on stderr.
- `local_search.cpp` is simulated annealing over gadgets with c ≥ 1.
  - Arguments: `n |A| seed seconds chordal [seed_g6 Amask]`.
- `eval_gadget.cpp` evaluates one gadget given as `n Amask m` followed by m edges.
- `blowup.py` evaluates clique blow-ups of BBV's gadget L. `show_g6.py` decodes graph6.

## Reproduction

```sh
g++ -O3 -march=native -o gadget_search gadget_search.cpp
geng -c -q 8 | ./gadget_search 3 2.24 0      # finds L, tau_inf = 9/4
geng -c -T -q 6 | ./gadget_search 4 1.74 1   # finds the 6-vertex chordal 7/4 gadget
geng -c -T -q 12 | ./gadget_search 4 1.75 1  # no output (17,566,431 graphs)
```

## Results (December 2026)

- General gadgets: none above 9/4 among connected H on at most 9 vertices with all A. For n = 10, independent A with |A| ≤ 3 was searched (see the card).
- Chordal gadgets: none above 7/4 among connected chordal H′ on at most 12 vertices, with all cliques A of size at most 4.
