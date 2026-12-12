import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Group

/-!
# Axial-Gauge Dimensional Collapse, Non-Abelian Bianchi Constraint Locus, and Torus Kernel Obstructions

Why does two-dimensional lattice Yang–Mills admit exact Migdal–Rusakov single-plaquette
factorization while four-dimensional Yang–Mills does not?

This module establishes three pure-kernel obstructions:
1. **Dimensional Plaquette-to-Chord Counting Dichotomy**: On the finite `d`-dimensional hypercubic
   lattice `{0, …, L}^d`, the number of independent link variables after maximal spanning-tree /
   axial gauge fixing is the cycle rank `β₁(Λ_L) = d L (L + 1)^(d - 1) - (L + 1)^d + 1`, whereas
   the number of elementary 2D plaquettes is `C(d, 2) L² (L + 1)^(d - 2)`.
   - In `d = 2`, `|P(Λ_L)| - β₁(Λ_L) = 0` for all `L`, and we exhibit an explicit non-abelian
     tree-gauge holonomy bijection `(G × G × G × G) ≃ (G × G × G × G)` on the `2 × 2` planar grid.
   - In `d = 3`, `|P(Λ_L)| - β₁(Λ_L) = L³ > 0` for all `L ≥ 1`.
   - In `d = 4`, `|P(Λ_L)| - β₁(Λ_L) = 3 L⁴ + 4 L³ > 0` for all `L ≥ 1`.
2. **Exact Non-Abelian 3-Cube Bianchi Identity and Single-Constraint Locus**: For *every*
   (not necessarily abelian) group `G` and every 12-edge link configuration `U` on `{0, 1}³`, the
   six origin-transported face holonomies `(W₁, W₂, W₃, W₄, W₅, W₆)` transform covariantly by
   simultaneous conjugation at `(0, 0, 0)` and satisfy `W₆ * W₅ * W₄ * W₃ * W₂ * W₁ = 1`. Using an
   explicit 7-edge spanning-tree section, the image of the 6-plaquette map is *characterized
   exactly* as that single-group-constraint Bianchi locus `{W ∈ G⁶ | W₆ * W₅ * W₄ * W₃ * W₂ * W₁ = 1}`,
   parametrized bijectively by `G⁵` (one `G`-valued constraint in `G⁶`, i.e., `G`-factor codimension `1`,
   which has real codimension `dim G` for a Lie group `G`—such as real codimension `3` for `SU(2)`).
   For every nontrivial group `G`, this image is a proper subset of `G⁶` (`cubeFaceHolonomies_not_surjective`),
   so no function on `G⁶` supported on `Set.range cubeFaceHolonomies` can equal a strictly positive
   single-plaquette product (`no_positive_single_plaquette_product_on_cube`); for every **finite
   nontrivial** group `G`, its finite cardinality satisfies `|Im(cubeFaceHolonomies)| = |G|⁵ < |G|⁶`
   (`card_range_cubeFaceHolonomies`).
3. **Clustering and `SO(4)` Rotational Obstructions for Factorized Periodic Torus Kernels**:
   The factorized 4D torus two-point kernel `∏_{μ=0}^3 exp(2 β cos(x_μ - y_μ))` (`β ≠ 0`) both
   fails infinite-distance cluster convergence along coordinate rays and violates `SO(4)`
   rotational invariance on explicit Pythagorean vectors `((5π/3, 0, 0, 0), (π, 4π/3, 0, 0))` of
   equal Euclidean norm `5π/3`.
-/

namespace TruthMines.YangMillsMassGapBarriers

/-- Integer cycle rank `β₁(Λ_L) = |E(Λ_L)| - |V(Λ_L)| + 1` of the `d`-dimensional hypercubic
lattice `{0, …, L}^d`, counting independent link variables after maximal spanning-tree gauge
fixing. -/
def hypercubicCycleRankZ (d L : ℕ) : ℤ :=
  (d : ℤ) * (L : ℤ) * ((L : ℤ) + 1) ^ (d - 1) - ((L : ℤ) + 1) ^ d + 1

/-- Integer count of elementary 2D plaquettes `C(d, 2) * L² * (L + 1)^(d - 2)` on `{0, …, L}^d`. -/
def hypercubicPlaquettesZ (d L : ℕ) : ℤ :=
  (d.choose 2 : ℤ) * (L : ℤ) ^ 2 * ((L : ℤ) + 1) ^ (d - 2)

/-- In two dimensions (`d = 2`), the plaquette count and spanning-tree cycle rank both equal `L²`,
leaving zero Bianchi constraints between plaquette holonomies. -/
theorem planar_plaquettes_eq_cycle_rank (L : ℕ) :
    hypercubicPlaquettesZ 2 L = (L : ℤ) ^ 2 ∧
      hypercubicCycleRankZ 2 L = (L : ℤ) ^ 2 ∧
      hypercubicPlaquettesZ 2 L - hypercubicCycleRankZ 2 L = 0 := by
  unfold hypercubicPlaquettesZ hypercubicCycleRankZ
  have hc : Nat.choose 2 2 = 1 := by decide
  rw [hc]
  norm_num
  constructor <;> ring

/-- In three dimensions (`d = 3`), plaquettes exceed independent gauge-invariant link chords by
`L³` (one Bianchi constraint per elementary 3-cube). -/
theorem three_dim_bianchi_surplus_eq_cube (L : ℕ) :
    hypercubicPlaquettesZ 3 L - hypercubicCycleRankZ 3 L = (L : ℤ) ^ 3 := by
  unfold hypercubicPlaquettesZ hypercubicCycleRankZ
  have hc : Nat.choose 3 2 = 3 := by decide
  rw [hc]
  norm_num
  ring

/-- In four dimensions (`d = 4`), `β₁(Λ_L) = 3 L⁴ + 8 L³ + 6 L²` while
`|P(Λ_L)| = 6 L⁴ + 12 L³ + 6 L²`, yielding an exact Bianchi constraint surplus of
`3 L⁴ + 4 L³ > 0` for every `L ≥ 1`. -/
theorem four_dim_bianchi_surplus_eq (L : ℕ) :
    hypercubicCycleRankZ 4 L = 3 * (L : ℤ) ^ 4 + 8 * (L : ℤ) ^ 3 + 6 * (L : ℤ) ^ 2 ∧
      hypercubicPlaquettesZ 4 L = 6 * (L : ℤ) ^ 4 + 12 * (L : ℤ) ^ 3 + 6 * (L : ℤ) ^ 2 ∧
      hypercubicPlaquettesZ 4 L - hypercubicCycleRankZ 4 L =
        3 * (L : ℤ) ^ 4 + 4 * (L : ℤ) ^ 3 := by
  unfold hypercubicPlaquettesZ hypercubicCycleRankZ
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [hc]
  norm_num
  refine ⟨by ring, by ring, by ring⟩

/-- Strict positivity of the 4D Bianchi constraint surplus `|P(Λ_L)| - β₁(Λ_L) ≥ 7` for `L ≥ 1`. -/
theorem four_dim_bianchi_surplus_pos {L : ℕ} (hL : 1 ≤ L) :
    7 ≤ hypercubicPlaquettesZ 4 L - hypercubicCycleRankZ 4 L := by
  rw [(four_dim_bianchi_surplus_eq L).2.2]
  have hLz : (1 : ℤ) ≤ (L : ℤ) := Nat.one_le_cast.mpr hL
  nlinarith [sq_nonneg ((L : ℤ) - 1), sq_nonneg (L : ℤ)]

/-- Constructive 2D planar `2 × 2` spanning-tree gauge holonomy bijection: fixing all vertical links
and bottom-row horizontal links of a `2 × 2` planar grid to `1 : G`, the four remaining horizontal
chord variables `(u₁, u₂, v₁, v₂)` map bijectively onto the four 2D plaquette holonomies for *every*
group `G` (explaining exact 2D Haar independence of plaquettes). -/
def planarTwoByTwoHolonomyEquiv (G : Type*) [Group G] :
    (G × G × G × G) ≃ (G × G × G × G) where
  toFun u := (u.1, u.1⁻¹ * u.2.1, u.2.2.1, u.2.2.1⁻¹ * u.2.2.2)
  invFun w := (w.1, w.1 * w.2.1, w.2.2.1, w.2.2.1 * w.2.2.2)
  left_inv u := by
    rcases u with ⟨u1, u2, v1, v2⟩
    simp
  right_inv w := by
    rcases w with ⟨w1, w2, w3, w4⟩
    simp

/-- Link configurations on the 12 oriented edges of the elementary 3-cube `{0, 1}³` (which embeds
into every 3D and 4D hypercubic lattice `{0, …, L}^d` with `L ≥ 1`). -/
structure CubeLinks (G : Type*) where
  x00 : G
  x10 : G
  x01 : G
  x11 : G
  y00 : G
  y10 : G
  y01 : G
  y11 : G
  z00 : G
  z10 : G
  z01 : G
  z11 : G

/-- Vertex gauge transformations on the 8 vertices of `{0, 1}³`. -/
structure CubeGauge (G : Type*) where
  g000 : G
  g100 : G
  g010 : G
  g110 : G
  g001 : G
  g101 : G
  g011 : G
  g111 : G

/-- Non-abelian lattice gauge action `(g · U)_{u→v} = g(u) * U_{u→v} * g(v)⁻¹` on `{0, 1}³`. -/
def cubeGaugeAct {G : Type*} [Group G] (g : CubeGauge G) (U : CubeLinks G) : CubeLinks G where
  x00 := g.g000 * U.x00 * g.g100⁻¹
  x10 := g.g010 * U.x10 * g.g110⁻¹
  x01 := g.g001 * U.x01 * g.g101⁻¹
  x11 := g.g011 * U.x11 * g.g111⁻¹
  y00 := g.g000 * U.y00 * g.g010⁻¹
  y10 := g.g100 * U.y10 * g.g110⁻¹
  y01 := g.g001 * U.y01 * g.g011⁻¹
  y11 := g.g101 * U.y11 * g.g111⁻¹
  z00 := g.g000 * U.z00 * g.g001⁻¹
  z10 := g.g100 * U.z10 * g.g101⁻¹
  z01 := g.g010 * U.z01 * g.g011⁻¹
  z11 := g.g110 * U.z11 * g.g111⁻¹

/-- Bottom (`z = 0`) oriented plaquette holonomy rooted at `(0, 0, 0)`. -/
def cubeFaceBot {G : Type*} [Group G] (U : CubeLinks G) : G :=
  U.x00 * U.y10 * U.x10⁻¹ * U.y00⁻¹

/-- Front (`y = 0`) oriented plaquette holonomy rooted at `(0, 0, 0)`. -/
def cubeFaceFront {G : Type*} [Group G] (U : CubeLinks G) : G :=
  U.z00 * U.x01 * U.z10⁻¹ * U.x00⁻¹

/-- Right (`x = 1`) oriented plaquette holonomy parallel-transported to `(0, 0, 0)` along
`z00 * x01`. -/
def cubeFaceRight {G : Type*} [Group G] (U : CubeLinks G) : G :=
  (U.z00 * U.x01) * (U.y11 * U.z11⁻¹ * U.y10⁻¹ * U.z10) * (U.z00 * U.x01)⁻¹

/-- Top (`z = 1`) oriented plaquette holonomy parallel-transported to `(0, 0, 0)` along `z00`. -/
def cubeFaceTop {G : Type*} [Group G] (U : CubeLinks G) : G :=
  U.z00 * (U.y01 * U.x11 * U.y11⁻¹ * U.x01⁻¹) * U.z00⁻¹

/-- Back (`y = 1`) oriented plaquette holonomy parallel-transported to `(0, 0, 0)` along
`z00 * y01`. -/
def cubeFaceBack {G : Type*} [Group G] (U : CubeLinks G) : G :=
  (U.z00 * U.y01) * (U.z01⁻¹ * U.x10 * U.z11 * U.x11⁻¹) * (U.z00 * U.y01)⁻¹

/-- Left (`x = 0`) oriented plaquette holonomy rooted at `(0, 0, 0)`. -/
def cubeFaceLeft {G : Type*} [Group G] (U : CubeLinks G) : G :=
  U.y00 * U.z01 * U.y01⁻¹ * U.z00⁻¹

/-- The 6-plaquette boundary coboundary map `∂₁ : CubeLinks G → G⁶` on `{0, 1}³`. -/
def cubeFaceHolonomies {G : Type*} [Group G] (U : CubeLinks G) :
    G × G × G × G × G × G :=
  (cubeFaceBot U, cubeFaceFront U, cubeFaceRight U, cubeFaceTop U, cubeFaceBack U, cubeFaceLeft U)

/-- Gauge covariance of all six origin-rooted 3-cube face holonomies: under an arbitrary non-abelian
vertex gauge transformation `g`, every face holonomy conjugates simultaneously by `g.g000`. -/
theorem cubeFaceHolonomies_gauge_covariant {G : Type*} [Group G]
    (g : CubeGauge G) (U : CubeLinks G) :
    cubeFaceHolonomies (cubeGaugeAct g U) =
      (g.g000 * cubeFaceBot U * g.g000⁻¹,
       g.g000 * cubeFaceFront U * g.g000⁻¹,
       g.g000 * cubeFaceRight U * g.g000⁻¹,
       g.g000 * cubeFaceTop U * g.g000⁻¹,
       g.g000 * cubeFaceBack U * g.g000⁻¹,
       g.g000 * cubeFaceLeft U * g.g000⁻¹) := by
  unfold cubeFaceHolonomies cubeGaugeAct
    cubeFaceBot cubeFaceFront cubeFaceRight cubeFaceTop cubeFaceBack cubeFaceLeft
  refine Prod.ext (by group) (Prod.ext (by group) (Prod.ext (by group)
    (Prod.ext (by group) (Prod.ext (by group) (by group)))))

/-- **Exact Non-Abelian 3-Cube Lattice Bianchi Identity**: for *every* group `G` and *every* 12-edge
link configuration `U` on `{0, 1}³`, the ordered product of the six origin-transported face
holonomies vanishes (`= 1`) in `G`. -/
theorem cube_nonabelian_bianchi_identity {G : Type*} [Group G] (U : CubeLinks G) :
    cubeFaceLeft U * cubeFaceBack U * cubeFaceTop U *
      cubeFaceRight U * cubeFaceFront U * cubeFaceBot U = 1 := by
  unfold cubeFaceLeft cubeFaceBack cubeFaceTop cubeFaceRight cubeFaceFront cubeFaceBot
  group

/-- Explicit 7-edge spanning-tree gauge section (`x00 = y00 = z00 = x01 = y01 = y10 = x11 = 1`)
realizing any prescribed 5-tuple of independent face holonomies `(W₁, W₂, W₃, W₄, W₅)`. -/
def cubeSpanningTreeSection {G : Type*} [Group G] (W1 W2 W3 W4 W5 : G) : CubeLinks G where
  x00 := 1
  x10 := W1⁻¹
  x01 := 1
  x11 := 1
  y00 := 1
  y10 := 1
  y01 := 1
  y11 := W4⁻¹
  z00 := 1
  z10 := W2⁻¹
  z01 := W1⁻¹ * W2⁻¹ * W3⁻¹ * W4⁻¹ * W5⁻¹
  z11 := W2⁻¹ * W3⁻¹ * W4⁻¹

/-- Evaluation of `cubeFaceHolonomies` on the 7-edge spanning-tree section. -/
theorem cubeFaceHolonomies_spanningTreeSection {G : Type*} [Group G] (W1 W2 W3 W4 W5 : G) :
    cubeFaceHolonomies (cubeSpanningTreeSection W1 W2 W3 W4 W5) =
      (W1, W2, W3, W4, W5, (W5 * W4 * W3 * W2 * W1)⁻¹) := by
  unfold cubeFaceHolonomies cubeSpanningTreeSection
    cubeFaceBot cubeFaceFront cubeFaceRight cubeFaceTop cubeFaceBack cubeFaceLeft
  refine Prod.ext (by group) (Prod.ext (by group) (Prod.ext (by group)
    (Prod.ext (by group) (Prod.ext (by group) (by group)))))

/-- **Exact Characterization of the 3-Cube Plaquette Image**: for every group `G`, the image of
`cubeFaceHolonomies : CubeLinks G → G⁶` is *precisely* the single-constraint non-abelian Bianchi
locus `{W ∈ G⁶ | W₆ * W₅ * W₄ * W₃ * W₂ * W₁ = 1}` (parametrized by `G⁵`, i.e., one `G`-valued
constraint in `G⁶`, of real codimension `dim G` when `G` is a Lie group). -/
theorem range_cubeFaceHolonomies_eq_bianchi_hypersurface (G : Type*) [Group G] :
    Set.range (cubeFaceHolonomies (G := G)) =
      {W : G × G × G × G × G × G |
        W.2.2.2.2.2 * W.2.2.2.2.1 * W.2.2.2.1 * W.2.2.1 * W.2.1 * W.1 = 1} := by
  ext ⟨W1, W2, W3, W4, W5, W6⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, hU⟩
    rcases Prod.mk.inj hU with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
    rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
    rcases Prod.mk.inj h4 with ⟨rfl, h5⟩
    rcases Prod.mk.inj h5 with ⟨rfl, rfl⟩
    exact cube_nonabelian_bianchi_identity U
  · intro hW
    refine ⟨cubeSpanningTreeSection W1 W2 W3 W4 W5, ?_⟩
    rw [cubeFaceHolonomies_spanningTreeSection]
    have hW6 : (W5 * W4 * W3 * W2 * W1)⁻¹ = W6 := by
      have hmul : W6 * (W5 * W4 * W3 * W2 * W1) = 1 := by
        simpa [mul_assoc] using hW
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    rw [hW6]

/-- Non-surjectivity of the 3-cube plaquette map for every nontrivial group `G`: `(g, 1, 1, 1, 1, 1)`
never arises as the face holonomies of any link configuration whenever `g ≠ 1`. -/
theorem cubeFaceHolonomies_not_surjective {G : Type*} [Group G] [Nontrivial G] :
    ¬ Function.Surjective (cubeFaceHolonomies (G := G)) := by
  intro hsurj
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨U, hU⟩ := hsurj (g, 1, 1, 1, 1, 1)
  have hmem : (g, (1 : G), (1 : G), (1 : G), (1 : G), (1 : G)) ∈
      Set.range (cubeFaceHolonomies (G := G)) := ⟨U, hU⟩
  rw [range_cubeFaceHolonomies_eq_bianchi_hypersurface] at hmem
  simp only [Set.mem_ofPred_eq, one_mul] at hmem
  exact hg hmem

/-- Bijection between `CubeLinks G` and `Fin 12 → G` equipping `CubeLinks G` with `Fintype`. -/
def cubeLinksEquivFin12 (G : Type*) : CubeLinks G ≃ (Fin 12 → G) where
  toFun U := fun i =>
    match i with
    | ⟨0, _⟩ => U.x00 | ⟨1, _⟩ => U.x10 | ⟨2, _⟩ => U.x01 | ⟨3, _⟩ => U.x11
    | ⟨4, _⟩ => U.y00 | ⟨5, _⟩ => U.y10 | ⟨6, _⟩ => U.y01 | ⟨7, _⟩ => U.y11
    | ⟨8, _⟩ => U.z00 | ⟨9, _⟩ => U.z10 | ⟨10, _⟩ => U.z01 | ⟨11, _⟩ => U.z11
  invFun f :=
    { x00 := f 0, x10 := f 1, x01 := f 2, x11 := f 3
      y00 := f 4, y10 := f 5, y01 := f 6, y11 := f 7
      z00 := f 8, z10 := f 9, z01 := f 10, z11 := f 11 }
  left_inv U := by cases U; rfl
  right_inv f := by
    funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩
    | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ => rfl

instance instFintypeCubeLinks (G : Type*) [Fintype G] : Fintype (CubeLinks G) :=
  Fintype.ofEquiv (Fin 12 → G) (cubeLinksEquivFin12 G).symm

/-- Explicit injective parameterization of the single-constraint Bianchi locus in `G⁶` by `G⁵`. -/
def bianchiParam {G : Type*} [Group G] (V : G × G × G × G × G) :
    G × G × G × G × G × G :=
  (V.1, V.2.1, V.2.2.1, V.2.2.2.1, V.2.2.2.2,
    (V.2.2.2.2 * V.2.2.2.1 * V.2.2.1 * V.2.1 * V.1)⁻¹)

/-- Exact finite-group cardinality of realizable 3-cube plaquette holonomies: for every finite
group `G`, `|Im(cubeFaceHolonomies)| = |G|⁵` (strictly smaller than `|G|⁶` for every finite
nontrivial group `G`, `1 < Fintype.card G`). -/
theorem card_range_cubeFaceHolonomies (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (Finset.univ.image (cubeFaceHolonomies (G := G))).card = Fintype.card G ^ 5 := by
  have himg_eq :
      Finset.univ.image (cubeFaceHolonomies (G := G)) =
        Finset.univ.image (bianchiParam (G := G)) := by
    ext W
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change W ∈ Set.range (cubeFaceHolonomies (G := G)) ↔ ∃ a, bianchiParam a = W
    rw [range_cubeFaceHolonomies_eq_bianchi_hypersurface]
    rcases W with ⟨W1, W2, W3, W4, W5, W6⟩
    simp only [Set.mem_ofPred_eq, bianchiParam]
    constructor
    · intro hW
      refine ⟨(W1, W2, W3, W4, W5), ?_⟩
      have hW6 : (W5 * W4 * W3 * W2 * W1)⁻¹ = W6 := by
        have hmul : W6 * (W5 * W4 * W3 * W2 * W1) = 1 := by
          simpa [mul_assoc] using hW
        exact (eq_inv_of_mul_eq_one_left hmul).symm
      simp [hW6]
    · rintro ⟨⟨V1, V2, V3, V4, V5⟩, hV⟩
      rcases Prod.mk.inj hV with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
      rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
      rcases Prod.mk.inj h4 with ⟨rfl, h5⟩
      rcases Prod.mk.inj h5 with ⟨rfl, rfl⟩
      group
  have hinj : Function.Injective (bianchiParam (G := G)) := by
    rintro ⟨A1, A2, A3, A4, A5⟩ ⟨B1, B2, B3, B4, B5⟩ h
    unfold bianchiParam at h
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
    rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
    rcases Prod.mk.inj h4 with ⟨rfl, h5⟩
    rcases Prod.mk.inj h5 with ⟨rfl, _⟩
    rfl
  rw [himg_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp [pow_succ, mul_assoc]

/-- Pointwise product-density obstruction on `{0, 1}³`: for any nontrivial group `G`, no
function `P_push` on `G⁶` vanishing outside `Set.range cubeFaceHolonomies` can equal a strictly
positive single-plaquette product `∏_{f=1}^6 ρ_f(W_f)` (`∀ f g, 0 < ρ_f g`). -/
theorem no_positive_single_plaquette_product_on_cube
    {G : Type*} [Group G] [Nontrivial G]
    (P_push : (G × G × G × G × G × G) → ℝ)
    (ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 : G → ℝ)
    (hsupp : ∀ W, W ∉ Set.range (cubeFaceHolonomies (G := G)) → P_push W = 0)
    (hpos1 : ∀ g, 0 < ρ1 g) (hpos2 : ∀ g, 0 < ρ2 g) (hpos3 : ∀ g, 0 < ρ3 g)
    (hpos4 : ∀ g, 0 < ρ4 g) (hpos5 : ∀ g, 0 < ρ5 g) (hpos6 : ∀ g, 0 < ρ6 g) :
    P_push ≠ fun W =>
      ρ1 W.1 * ρ2 W.2.1 * ρ3 W.2.2.1 * ρ4 W.2.2.2.1 * ρ5 W.2.2.2.2.1 * ρ6 W.2.2.2.2.2 := by
  intro heq
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hnot : (g, (1 : G), (1 : G), (1 : G), (1 : G), (1 : G)) ∉
      Set.range (cubeFaceHolonomies (G := G)) := by
    rw [range_cubeFaceHolonomies_eq_bianchi_hypersurface]
    simp [hg]
  have hzero : P_push (g, 1, 1, 1, 1, 1) = 0 := hsupp _ hnot
  have hprod_pos :
      0 < ρ1 g * ρ2 1 * ρ3 1 * ρ4 1 * ρ5 1 * ρ6 1 := by
    have p1 := hpos1 g
    have p2 := hpos2 1
    have p3 := hpos3 1
    have p4 := hpos4 1
    have p5 := hpos5 1
    have p6 := hpos6 1
    positivity
  have hval := congr_fun heq (g, 1, 1, 1, 1, 1)
  linarith

/-- Factorized 4D periodic torus/cosine two-point kernel
`∏_{μ=0}^3 exp(2 β cos(x_μ - y_μ))` appearing in maximal-torus single-plaquette 4D lift proposals. -/
noncomputable def factorizedCosineTwoPoint4 (beta : ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  ∏ μ : Fin 4, Real.exp (2 * beta * Real.cos (x μ - y μ))

/-- Explicit 4-vector constructor on `Fin 4 → ℝ` with clean definitional evaluations. -/
def vec4 (a b c d : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- Coordinate ray `t ↦ (t, 0, 0, 0)` in `ℝ⁴`. -/
def timeAxisVec4 (t : ℝ) : Fin 4 → ℝ :=
  vec4 t 0 0 0

/-- Evaluation of `factorizedCosineTwoPoint4` along the Euclidean time axis at `2 π n` (`n : ℕ`)
versus `(2 n + 1) π`. -/
theorem factorizedCosineTwoPoint4_periodic_peaks_and_troughs (beta : ℝ) (n : ℕ) :
    factorizedCosineTwoPoint4 beta (timeAxisVec4 (2 * Real.pi * (n : ℝ))) 0 =
        Real.exp (8 * beta) ∧
      factorizedCosineTwoPoint4 beta (timeAxisVec4 ((2 * (n : ℝ) + 1) * Real.pi)) 0 =
        Real.exp (4 * beta) := by
  have hc_even : Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
    have h1 : 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) := by ring
    rw [h1, Real.cos_nat_mul_two_pi]
  have hc_odd : Real.cos ((2 * (n : ℝ) + 1) * Real.pi) = -1 := by
    have h1 : (2 * (n : ℝ) + 1) * Real.pi = Real.pi + (n : ℝ) * (2 * Real.pi) := by ring
    rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  constructor
  · unfold factorizedCosineTwoPoint4 timeAxisVec4
    rw [Fin.prod_univ_four]
    dsimp [vec4]
    rw [sub_zero, sub_zero, hc_even, Real.cos_zero]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · unfold factorizedCosineTwoPoint4 timeAxisVec4
    rw [Fin.prod_univ_four]
    dsimp [vec4]
    rw [sub_zero, sub_zero, hc_odd, Real.cos_zero]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- **Failure of Infinite-Distance Cluster Decomposition**: for every `β ≠ 0`,
`t ↦ factorizedCosineTwoPoint4 β (t, 0, 0, 0) 0` has *no* limit as `t → +∞`, so subtracting any
putative vacuum constant `c` never yields `lim_{t → +∞} (S₂(t e₀, 0) - c) = 0`. -/
theorem factorizedCosineTwoPoint4_no_cluster_limit {beta : ℝ} (hbeta : beta ≠ 0) :
    ¬ ∃ L : ℝ, Filter.Tendsto
        (fun t : ℝ => factorizedCosineTwoPoint4 beta (timeAxisVec4 t) 0)
        Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have heven_atTop : Filter.Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ))
      Filter.atTop Filter.atTop := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact Filter.Tendsto.const_mul_atTop h2pi tendsto_natCast_atTop_atTop
  have hodd_atTop : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * Real.pi)
      Filter.atTop Filter.atTop := by
    have h2n1 : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    exact Filter.Tendsto.atTop_mul_const Real.pi_pos h2n1
  have hLeven : Filter.Tendsto
      (fun n : ℕ => factorizedCosineTwoPoint4 beta (timeAxisVec4 (2 * Real.pi * (n : ℝ))) 0)
      Filter.atTop (nhds L) := hL.comp heven_atTop
  have hLodd : Filter.Tendsto
      (fun n : ℕ => factorizedCosineTwoPoint4 beta (timeAxisVec4 ((2 * (n : ℝ) + 1) * Real.pi)) 0)
      Filter.atTop (nhds L) := hL.comp hodd_atTop
  have heq_even : (fun n : ℕ =>
      factorizedCosineTwoPoint4 beta (timeAxisVec4 (2 * Real.pi * (n : ℝ))) 0) =
      fun _ => Real.exp (8 * beta) := by
    ext n
    exact (factorizedCosineTwoPoint4_periodic_peaks_and_troughs beta n).1
  have heq_odd : (fun n : ℕ =>
      factorizedCosineTwoPoint4 beta (timeAxisVec4 ((2 * (n : ℝ) + 1) * Real.pi)) 0) =
      fun _ => Real.exp (4 * beta) := by
    ext n
    exact (factorizedCosineTwoPoint4_periodic_peaks_and_troughs beta n).2
  rw [heq_even] at hLeven
  rw [heq_odd] at hLodd
  have h1 : L = Real.exp (8 * beta) := tendsto_nhds_unique hLeven tendsto_const_nhds
  have h2 : L = Real.exp (4 * beta) := tendsto_nhds_unique hLodd tendsto_const_nhds
  have hexp_eq : Real.exp (8 * beta) = Real.exp (4 * beta) := h1.symm.trans h2
  have hlin : 8 * beta = 4 * beta := Real.exp_injective hexp_eq
  apply hbeta
  linarith

/-- **Failure of Euclidean `SO(4)` Rotational Invariance**: the Pythagorean vectors
`x = (5π/3, 0, 0, 0)` and `x' = (π, 4π/3, 0, 0)` in `ℝ⁴` have identical Euclidean norm squared
`(5π/3)² = 25π²/9`, yet `factorizedCosineTwoPoint4 β x 0 = exp(7β) ≠ exp(β) =
factorizedCosineTwoPoint4 β x' 0` for every `β ≠ 0`. -/
theorem factorizedCosineTwoPoint4_breaks_SO4_rotation_invariance {beta : ℝ} (hbeta : beta ≠ 0) :
    let x : Fin 4 → ℝ := vec4 (5 * Real.pi / 3) 0 0 0
    let xRot : Fin 4 → ℝ := vec4 Real.pi (4 * Real.pi / 3) 0 0
    (∑ μ : Fin 4, (x μ) ^ 2 = ∑ μ : Fin 4, (xRot μ) ^ 2) ∧
      factorizedCosineTwoPoint4 beta x 0 = Real.exp (7 * beta) ∧
      factorizedCosineTwoPoint4 beta xRot 0 = Real.exp beta ∧
      factorizedCosineTwoPoint4 beta x 0 ≠ factorizedCosineTwoPoint4 beta xRot 0 := by
  dsimp only
  have hnorm :
      (∑ μ : Fin 4, (vec4 (5 * Real.pi / 3) 0 0 0 μ) ^ 2) =
        ∑ μ : Fin 4, (vec4 Real.pi (4 * Real.pi / 3) 0 0 μ) ^ 2 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp [vec4]
    ring
  have hcos53 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    have h1 : 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    have h1 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.cos_pi_div_three]
  have hx_val : factorizedCosineTwoPoint4 beta (vec4 (5 * Real.pi / 3) 0 0 0) 0 =
      Real.exp (7 * beta) := by
    unfold factorizedCosineTwoPoint4
    rw [Fin.prod_univ_four]
    dsimp [vec4]
    rw [sub_zero, sub_zero, hcos53, Real.cos_zero]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hxRot_val : factorizedCosineTwoPoint4 beta (vec4 Real.pi (4 * Real.pi / 3) 0 0) 0 =
      Real.exp beta := by
    unfold factorizedCosineTwoPoint4
    rw [Fin.prod_univ_four]
    dsimp [vec4]
    rw [sub_zero, sub_zero, sub_zero, Real.cos_pi, hcos43, Real.cos_zero]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  refine ⟨hnorm, hx_val, hxRot_val, ?_⟩
  rw [hx_val, hxRot_val]
  intro heq
  have hlin : 7 * beta = beta := Real.exp_injective heq
  apply hbeta
  linarith

end TruthMines.YangMillsMassGapBarriers
