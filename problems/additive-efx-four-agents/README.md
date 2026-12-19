# additive-efx-four-agents

Status: open

## Problem Statement
Prove or refute the existence of a complete strong `EFX_0` (`IsEFX0`) allocation for `4` agents (`Fin 4`) and an arbitrary finite set of indivisible goods `G` (`[Fintype G]`) under arbitrary nonnegative real (and integer) additive valuations:

$$\forall v : \text{Fin } 4 \to G \to \mathbb{R}_{\ge 0},\quad \exists X : \text{Fin } 4 \to \text{Finset } G,\quad \text{IsCompleteAllocation } X \;\wedge\; \text{IsEFX0 } v\; X.$$

### External Baseline & Closest Known Results
- **3 agents, general `m` (complete EFX):** Chaudhury, Garg, and Mehlhorn (*EC 2020* / *JACM* 71(1), 2024).
- **4 agents, general `m`, at most 1 unallocated item (`|U| <= 1`):** Berger, Cohen, Feldman, and Fiat (*AAAI 2022*, `arXiv:2102.10654`).
- **4 agents, complete EFX for small `m`:** `m <= n + 4 = 8` (Bratby, `arXiv:2612.20620`) and `m <= 9` (Alkassar, Fouz, and Mehlhorn, `arXiv:2608.08590`).
- **General `m` complete EFX for 4 additive agents:** Open (value 45).

## Approach & Constraints
- Structural and algorithmic proof only (non-degenerate perturbation + envy/champion graph + multi-agent bundle/half-bundle restructuring under a strictly increasing finite-domain potential, or explicit obstruction/counterexample if any invariant fails); no large Z3 linear-arithmetic case-split trees and no external `certificates/`.
- Pure Lean 4 (`0 sorry`, `0 warnings`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`).

## Current State
- Initialized card and clean branch `additive-efx-four-agents` off `upstream/main` (reusing `TruthMines.AdditiveEFX.Basic`).
- Auditing the exact `|U| = 1` obstruction in Berger–Cohen–Feldman–Fiat (`arXiv:2102.10654`) where two unallocated items `(g, h)` were used (`C_g` vs `C_h`) versus a single unallocated item `g` (`C_g` + internal half-bundle/prefix champion edges), paired with fast adversarial simulation across arbitrary `m`.
