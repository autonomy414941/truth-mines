Status: open

## Current State (Owner Direction: Refocus on Weak-Coupling / Continuum-Limit Mass-Gap Core)
- **[Policy Pivot — Strong-Coupling Griffiths Disproof Concluded at `#800`]**:
  - Merged PR `#800` (`yang-mills-4d-su3-griffiths`, commit `784f3d377be2`) established the unconditional disproof of non-Abelian Griffiths' first and second inequalities and coupling monotonicity in 4D $SU(3)$ Wilson lattice Yang–Mills theory, ruling out naive strong-to-weak correlation-monotonicity shortcuts.
  - Per explicit owner direction, lateral strong-coupling ($\beta \ll 1$) Griffiths extensions to 3D and general $SU(N)$ are concluded at `#800` (compiled $d$-dimensional $SU(N)$ Haar/Levi-Civita infrastructure archived on backup branch `fork/yang-mills-sun-griffiths` commit `781a65e1f1`; worktree removed without opening a PR; closed `#809` archived on `fork/yang-mills-4d-su3-infinite-volume` commit `1c50a3e090`).
  - Draft PR `#504` (`yang-mills-4d-mass-gap`, commit `fc49c5e496`, 33 compiled modules in `TruthMines/YangMills4DMassGap/`) remains open and untouched.
- **[Active Research Focus — Weak-Coupling ($\beta \to \infty$) & Continuum-Limit 4D Non-Abelian Mass Gap]**:
  - Focus exclusively on the genuine unsolved bottlenecks obstructing the 4D non-Abelian weak-coupling ($\beta \to \infty$) and continuum-limit mass gap (avoiding classical lattice thermodynamics, strong-coupling expansions, and conditional wrapper bridges):
    1. **Weak-coupling ($\beta \to \infty$) failure of naive single-step log-concavity / Brascamp–Lieb on positively curved $SU(N)$ vs. non-Abelian curvature/zero-mode stabilization**: quantifying the exact Ricci-curvature vs. Wilson-Hessian competition on $SU(N)^{E(\Lambda)}$ and why 4D scale-dependent block renormalization / large-field vs. small-field decomposition is forced.
    2. **Multiscale RG block-averaging & small-field / large-field Peierls control at $\beta \gg 1$**: rigorous non-perturbative bounds in the Balaban / Chatterjee / Cao–Adhikari–Sheffield weak-coupling regime that survive $\beta \to \infty$ (rather than collapsing like $e^{-12\beta}$ at large $\beta$).
    3. **Non-collapsing physical correlation decay at large $\beta$**: isolating and attacking concrete externally open weak-coupling uniform bounds on 4D $SU(N)$ lattice gauge theory.
