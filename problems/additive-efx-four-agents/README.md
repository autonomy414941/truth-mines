# additive-efx-four-agents

- Status: open
- Target: TruthMines/AdditiveEFX/FourAgentsComplete.lean

## Goal
Prove complete additive `EFX₀` (`IsEFX0`) existence for 4 agents (`Fin 4`) and an arbitrary finite set of indivisible goods `G` (`[Fintype G]`, arbitrary $m = |G|$) over `ℤ` and `ℝ` in 100% pure Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only), using general-$m$ structural champion-graph and multi-VIP lexicographic arguments (no giant Z3 case-splits or `certificates/`).

## Verified Structural Results
1. **Non-degeneracy & Basic Topology Reduction**: Constructive $2^{m+1}$ perturbation reduces general nonnegative additive profiles to positive non-degenerate profiles. Of 186 canonical $|U|=1$ basic $(E_X, G_g)$ topologies without basic PI-cycles, 61 are eliminated by the 10-line general-$m$ Source-2-Cycle Lemma.
2. **Envy-Free $|U|=1$ Universal-$m$ Structure**:
   - Proved on paper and verified in 0.15s universal-$m$ `QF_LRA` that two disjoint good $g$-2-cycles (`|C_g| = 2+2`) are impossible for all $m \in \mathbb{N}$ via a zero-$g$ 4-agent PI edge set from Theorem 3.16 + Corollary 3.18.
   - Established the general-$m$ Lexicographic Advancement & Shielded Sub-Trimming rule (combining cyclic upper-half shifts $A_j = T_{j+1} \cup B_j$ where $v_j(A_j) > uX_j$, Claim 5.9 competitor shielding, and non-VIP threshold relaxation).
3. **24-Permutation Lexicographic Global Maxima Audit**:
   - Exhaustive C verification on non-degenerate `CGMMM21` shows **18 / 24** lexicographic orderings (all 3 VIPs $\ne 0$) attain their unique global maximum at $|U| = 0$.
   - Across 510 adversarial hill-climbing mutations at $m = 9, 10$ (>1.2B allocations), 2-copy glued `CGMMM21` ($m = 18$), and 4-copy $\mathbb{Z}_4$-rotated `CGMMM21` ($m = 36$, equal weights and geometric scales $(1, 10^3, 10^6, 10^9)$), at least **3 / 4** VIPs (**$\ge 18 / 24$** orderings) always attain $|U| = 0$.

## Next Steps
1. Close the universal-$m$ paper proof across all remaining $|U|=1$ topologies and the multi-VIP / 3-agent CGM20 completion step at blocked `CGMMM21` states.
2. Implement `NonDegenerate.lean`, `ChampionGraph.lean`, `AlmostFullFourAgents.lean`, and `FourAgentsComplete.lean`, run `check_prior_art.py --markdown` + `check_submission.py`, and open an early Draft PR once core theorem statements and architecture are in place.
