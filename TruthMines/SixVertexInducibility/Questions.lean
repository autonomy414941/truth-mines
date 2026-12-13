import TruthMines.Frontier
import TruthMines.SixVertexInducibility.Witnesses

/-!
# Named Questions and Open Frontier for Six-Vertex Graph Inducibility (`F_{33}`)

Registers the improved pure-kernel rational lower bound on the inducibility constant `λ_{F_{33}}`
of the six-vertex graph `graph33` (`F_{33}`, edges `{0/1, 0/2, 0/4, 0/5, 1/2, 1/5}` with
isolated vertex `3`) from Table 3 of Bodnár, Gao, León, Liu, Pikhurko, and Sun
(`arXiv:2606.00290v4`, Nov 2026) and Table 1 of Bo Zhang (`hexagon:2612.00672v2`, Dec 2026),
together with the remaining open exact-inducibility upper-bound question:

- **Newly Settled Lower-Bound Improvement (`Graph33InducibilityImprovedBoundQuestion`,
  `graph33InducibilityImprovedBound_holds`)**:
  `5155751507298798888562965585388193007 / 67871664982572168406250000000000000000 ≤ inducibility graph33`
  (`≈ 0.075963238983789`), strictly improving both `0.0688329004` (`arXiv:2606.00290v4`) and
  `0.0757017270` (`hexagon:2612.00672v2`, closing `99.28%` of the remaining gap to the numerical
  `N = 8` flag-algebra SDP upper bound `0.0759651323`).
- **Open Upper-Bound / Exactness Problem (`Graph33InducibilityFlagUpperBoundQuestion`)**:
  Whether `inducibilityUpper graph33 ≤ 759651323 / 10000000000` (certifying the numerical
  `N = 8` flag-algebra SDP upper bound of Bodnár et al. 2026).
-/

set_option autoImplicit false

namespace TruthMines.SixVertexInducibility

/-- **Improved Lower Bound on Six-Vertex Inducibility `λ_{F_{33}}`**:
Does the inducibility constant `λ_{F_{33}}` of the six-vertex graph `graph33`
(edges `{0/1, 0/2, 0/4, 0/5, 1/2, 1/5}`, vertex `3` isolated) satisfy
`5155751507298798888562965585388193007 / 67871664982572168406250000000000000000 ≤ inducibility graph33`
(`≈ 0.075963238983789 > 0.0757017270 > 0.0688329004`)? -/
@[open_question,
  search_keys "2606.00290" "2612.00672" "inducibility of 6-vertex graphs" "F_33" "0.0759651323"]
def Graph33InducibilityImprovedBoundQuestion : Prop :=
  (5155751507298798888562965585388193007 : ℝ) /
    67871664982572168406250000000000000000 ≤ inducibility graph33

theorem graph33InducibilityImprovedBound_holds :
    Graph33InducibilityImprovedBoundQuestion :=
  graph33_inducibility_lower_bound

/-- **Open Flag-Algebra Upper-Bound Certification Question for `F_{33}`**:
Does `inducibilityUpper graph33 ≤ 759651323 / 10000000000` (`0.0759651323`, the uncertified
`N = 8` plain flag-algebra SDP value in Table 3 of Bodnár, Gao, León, Liu, Pikhurko, and Sun,
`arXiv:2606.00290v4`)? -/
@[open_question,
  search_keys "2606.00290" "inducibility of 6-vertex graphs" "F_33 upper bound" "0.0759651323"]
def Graph33InducibilityFlagUpperBoundQuestion : Prop :=
  inducibilityUpper graph33 ≤ (759651323 : ℝ) / 10000000000

#frontier

end TruthMines.SixVertexInducibility
