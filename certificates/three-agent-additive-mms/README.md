# Certificate: `(12 / 13)`-Maximin-Share Existence for Three Additive Goods Agents

This directory contains the exact integer Motzkin transposition proof-tree certificate
(`proof_12_13.bin.xz`) and dual independent verifiers (`verify.cpp` and `independent_verify.py`)
discharging the finite emptiness hypothesis `∃ tree : ProofNode, checkRootProof 12 13 tree = true`
formalized in [`TruthMines/Results/ThreeAgentMMS/Statement.lean`](../../TruthMines/Results/ThreeAgentMMS/Statement.lean) and [`Solution.lean`](../../TruthMines/Results/ThreeAgentMMS/Solution.lean).

Together with the Lean 4 soundness proof `threeAgentAdditiveGoodsMMS_twelve_thirteenths`, this
establishes that every 3-agent indivisible-goods instance with nonnegative additive valuations
admits a `(12 / 13)`-MMS (`0.923076923...`) allocation, strictly improving the `11 / 12`
(`0.916666667...`) bound of Feige and Norkin (`arXiv:2205.05363`, 2022).

## Proof-Tree Format (`TM3MMS01`)

- **Header (`16` bytes)**: ASCII magic `"TM3MMS01"`, followed by little-endian `uint32` `num` (`12`)
  and `den` (`13`), with `0 < num ≤ den` and `hi_num = 3 * den - 2 * num = 15`.
- **Canonical 116-Row Base System (`buildRootRows num den` on `81` variables `w_{i,a} ≥ 0`)**:
  - Rows `0..80`: strict singleton bounds `w_{i,a} < num / den`.
  - Rows `81..98`: non-strict unit-slice equality bounds `± ∑_{coord(a,i)=s} w_{i,a} ≤ ± den / den`.
  - Rows `99..110`: strict off-diagonal hard-slice bounds `∑_{coord(a,d)=s} w_{j,a} < num / den`
    for `d ≠ j` and `s ∈ {1, 2}`.
  - Rows `111..115`: non-strict 48-fold commuting symmetry-breaking inequalities (`w_{1,(0,0,0)} ≤ w_{0,(0,0,0)}`,
    `w_{2,(0,0,0)} ≤ w_{1,(0,0,0)}`, and cyclic slice-order bounds for `(d, j) ∈ {(0,1), (1,2), (2,0)}`).
- **Recursive Nodes (`ProofNode`)**:
  - `0x00` (`leaf`): non-empty sequence of `(row_idx, mult)` uvarint pairs with strictly increasing
    valid `row_idx`, positive integer multipliers `mult ≥ 1`, at least one active strict (`<`) row,
    `∑_t mult_t * A[row_t, k] ≥ 0` for all `k ∈ {0..80}`, and `∑_t mult_t * rhs_num[row_t] ≤ 0`.
    By Motzkin's transposition theorem on `w ≥ 0`, `0 ≤ LHS < RHS ≤ 0`, certifying emptiness of the branch.
  - `0x01` (`splitCnC`): `(i1, sk, mask)` with `0 ≠ mask ⊆ slice_mask(i1, sk)`, branching into Child L
    (`w_{j1}(S) < num/den`, `w_{j2}(S) < num/den`) and Child H (`-w_{j1}(S) < -hi_num/den`,
    `-w_{j2}(S) < -hi_num/den`) via `IsSymHardTensor27Goods.paired_cnc_dichotomy`.
  - `0x02` (`splitPart`): 3-tuple of 27-bit masks `(q0, q1, q2)` forming a disjoint cover of all 27
    atoms, branching into `w_0(q0) < num/den`, `w_1(q1) < num/den`, and `w_2(q2) < num/den`.

## Certified Statistics (`12 / 13`)

- Leaves: `658,237` (`1 + 199,148 + 2 × 229,544 = 658,237`)
- `SplitCnC` internal nodes: `199,148`
- `SplitPart` internal nodes: `229,544`
- Total Motzkin dual terms across leaves: `8,234,643`
- Maximum integer multiplier: `13,860`
- Maximum tree depth: `98`

## Running Verification

```sh
python3 -E -B -O tools/verify_certificates.py certificates/three-agent-additive-mms --tier all
```
