import TruthMines.Frontier
import TruthMines.FewFacetPolytopeDiameter.PolarityAndPerturbation

/-!
# Named Questions and Frontier for Few-Facet Polytope Diameter (Hirsch Conjecture)

Registers the formally settled chirotope pseudomanifold, vertex-figure link realizability,
facet-ridge connectivity, two-stage H-polytope perturbation/polarity transfer, and unconditional
`n - d ≤ 5` / `d ≤ 5` Hirsch theorems alongside the two lowest-dimensional open Hirsch and `d`-step
conjectures, sharply separating three regimes:

1. **Classical `n - d ≤ 5` and `d ≤ 5` (Klee–Walkup, *Acta Math.* 117, 1967 — proved
   unconditionally in Lean 4's kernel up to arbitrary bounded convex H-polytopes)**:
   - `ChirotopePseudomanifoldAndEncodingSoundness`: universal pseudomanifold ridge uniqueness in
     every `UniformChirotope m n` (`m + 2 ≤ n`), strict supporting-hyperplane characterization of
     chirotope facets, universal facet-ridge connectivity (`chirotopeOfPoints_facet_connected`),
     central-projection vertex-link realizability (`exists_generalPosition_link_points`),
     pure-kernel `NatTrie` RUP refutation soundness, the Bremner–Deza–Hua–Schewe common-vertex
     reduction, and the two-stage perturbation and polarity diameter transfer theorem
     `hPolytope_edgeReachWithin_of_generalPosition_bound` carrying general-position polar diameter
     bounds back to the 1-skeleton (`Set.extremePoints ℝ`, `IsPolytopeEdge`, `EdgeReachWithin`) of
     any bounded convex H-polytope `hPolytope A b`.
   - `KleeWalkupFiveStepTheorem`: exact canonical end-disjoint geodesic path-type counts
     `(0, 0, 1, 4, 10, 20)` for `(d, 2d, d + 1)` (`d = 2 .. 7`), all-dimension geodesic exclusion
     `no_disjoint_geodesic_few_facets_le_five` across `1 ≤ n - d ≤ 5` (`55` trimmed pure-RUP kernel
     certificates, zero `sorry`, zero `native_decide`), unconditional general-position polar
     diameter bounds (`few_facet_hirsch_points_le_five`, `klee_walkup_five_step_points_unconditional`),
     and **unconditional 1-skeleton vertex-edge diameter bounds on arbitrary bounded convex
     H-polytopes** `≤ n - d` for `n ≤ d + 5` (`few_facet_hirsch_hPolytope_le_five`) and `≤ d` for
     `n = 2d, d ≤ 5` (`klee_walkup_five_step_hPolytope_unconditional`) with **zero** general-
     position, simplicity, interior, or external link/connectivity hypotheses.
2. **Known literature results beyond `n - d = 5` (externally re-verified via `cake_lpr`, not
   claimed as open)**:
   - `n - d = 6` (`Δ(d, d + 6) ≤ 6`, in particular **`Δ(6, 12) = 6`**): proved by Bremner–Schewe
     (`https://arxiv.org/abs/0809.0915`, *Experimental Mathematics* 20(3), 259–268, 2011; `10`
     canonical `(6, 12, 7)` path types).
   - Low-dimensional `n - d ∈ {7, 8}` (`Δ(4, 11) = 6`, `Δ(5, 12) = 7`, `Δ(4, 12) = 7`): proved by
     Bremner–Schewe (`https://arxiv.org/abs/0809.0915`) and Bremner–Deza–Hua–Schewe
     (`https://arxiv.org/abs/0911.4982`, *Optim. Methods Softw.* 28(3), 442–450, 2013).
3. **Genuinely open Hirsch and `d`-step frontiers**:
   - `SixDimThirteenFacetsDiameterSevenConjecture` (**`Δ(6, 13) = 7`**, smallest open Hirsch case;
     Bremner–Deza–Hua–Schewe 2013 established `Δ(6, 13) ∈ {7, 8}`, and `414` of `486` canonical
     `(6, 13, 8)` path types are refuted by `cake_lpr` in
     `experiments/diameter-six-polytopes-thirteen-facets/`): every general-position configuration of
     `13` points in `ℝ^6` has facet-ridge diameter at most `7` (which by
     `six_dim_thirteen_facets_hPolytope_reduction` immediately bounds the 1-skeleton diameter of
     every bounded `6`-dimensional H-polytope with `13` linear inequalities by `7`).
   - `SevenStepFourteenFacetsConjecture` (**`Δ(7, 14) = 7`**, smallest open `d`-step case,
     `7 ≤ Δ(7, 14) ≤ 9`, `20` canonical `(7, 14, 8)` path types): every general-position
     configuration of `14` points in `ℝ^7` has facet-ridge diameter at most `7`.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-! ## Settled results -/

/-- **Chirotope Pseudomanifold Ridge Uniqueness, Supporting-Hyperplane Realization, Facet-Ridge
Connectivity, Pure-Kernel Path-Refutation Reduction, and Polarity-Perturbation Transfer**:
In every uniform chirotope `C : UniformChirotope m n` (`m + 2 ≤ n`), every `m`-element ridge of
every facet lies in a unique second facet; on every general-position point configuration in
`ℝ^{m + 1}`, chirotope facets are precisely the `(m + 1)`-subsets spanning strict supporting
hyperplanes and every pair of facets is connected by a finite facet-ridge walk; any pure-kernel
`verifyAllPathRefutations` certificate eliminates all end-disjoint facet geodesics of length `k`;
and via two-stage perturbation and polarity, any general-position polar diameter bound `k` carries
over unconditionally to the 1-skeleton vertex-edge graph of every bounded convex H-polytope
`hPolytope A b`. -/
@[open_question, search_keys "oriented matroid chirotope pseudomanifold" "Grassmann Plucker ridge uniqueness" "polytope polarity perturbation diameter" "polytope diameter SAT encoding soundness"]
def ChirotopePseudomanifoldAndEncodingSoundness : Prop :=
  (∀ {m n : ℕ} (C : UniformChirotope m n), m + 2 ≤ n →
    ∀ {R : Finset (Fin n)}, R.card = m → ∀ {a : Fin n}, a ∉ R →
      C.IsFacet (insert a R) → ∃! w : Fin n, w ∉ insert a R ∧ C.IsFacet (insert w R)) ∧
  (∀ {m n : ℕ} {p : Fin n → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p), m + 2 ≤ n →
    ∀ {T : Finset (Fin n)}, T.card = m + 1 →
      ((chirotopeOfPoints hgp).IsFacet T ↔
        ∃ (ν : Fin (m + 1) → ℝ) (c : ℝ),
          (∀ t ∈ T, ∑ j : Fin (m + 1), ν j * p t j = c) ∧
          (∀ x ∉ T, c < ∑ j : Fin (m + 1), ν j * p x j))) ∧
  (∀ {m n : ℕ} {p : Fin n → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p)
    {F G : Finset (Fin n)},
      (chirotopeOfPoints hgp).IsFacet F →
      (chirotopeOfPoints hgp).IsFacet G →
      ∃ L : ℕ, (chirotopeOfPoints hgp).ReachWithin F L G) ∧
  (∀ {m n k : ℕ}, m + 2 ≤ n →
    ∀ {certs : List (List ClauseRule × List (Clause × List ℕ))},
      verifyAllPathRefutations m n k certs = true →
      ∀ (C : UniformChirotope m n) (P : Fin (k + 1) → Finset (Fin n)),
        ¬ C.IsDisjointFacetGeodesic P) ∧
  (∀ {m n k : ℕ}, 1 ≤ k →
    ∀ (C : UniformChirotope m n),
      (∀ F G : Finset (Fin n),
        C.IsFacet F → C.IsFacet G → (F ∩ G).Nonempty → C.ReachWithin F (k - 1) G) →
      (∀ P : Fin (k + 1) → Finset (Fin n), ¬ C.IsDisjointFacetGeodesic P) →
      ∀ {F : Finset (Fin n)}, C.IsFacet F →
        ∀ (L : ℕ) {G : Finset (Fin n)}, C.ReachWithin F L G → C.ReachWithin F (k - 1) G) ∧
  (∀ {m n k : ℕ},
    (∀ {p : Fin n → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p)
      {F G : Finset (Fin n)},
      (chirotopeOfPoints hgp).IsFacet F →
      (chirotopeOfPoints hgp).IsFacet G →
      (chirotopeOfPoints hgp).ReachWithin F k G) →
    ∀ {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ},
      Bornology.IsBounded (hPolytope A b) →
      ∀ {u v : Fin (m + 1) → ℝ},
        u ∈ (hPolytope A b).extremePoints ℝ →
        v ∈ (hPolytope A b).extremePoints ℝ →
        EdgeReachWithin (hPolytope A b) u k v)

theorem chirotopePseudomanifoldAndEncodingSoundness_proved :
    ChirotopePseudomanifoldAndEncodingSoundness :=
  ⟨fun C hn _ hR _ ha hP => C.ridge_unique_other_facet hn hR ha hP,
    fun hgp hn _ hcard => exists_strict_supporting_hyperplane_iff_isFacet hgp hn hcard,
    fun hgp _ _ hF hG => chirotopeOfPoints_facet_connected hgp hF hG,
    fun hm _ hver C P => no_disjoint_geodesic_of_all_types_refuted hm hver C P,
    fun hk C hshare hnodisj _ hF L _ hFG =>
      bremner_deza_hua_schewe_diameter_reduction hk C hshare hnodisj hF L hFG,
    fun hBound _ _ hBdd _ _ hu hv =>
      hPolytope_edgeReachWithin_of_generalPosition_bound hBound hBdd hu hv⟩

/-- **Unconditional Classical Few-Facet Hirsch (`n - d ≤ 5`) and Klee–Walkup `d`-Step (`d ≤ 5`)
Theorem on Arbitrary Bounded Convex H-Polytopes (Klee–Walkup, *Acta Math.* 117, 1967)**:
Canonical end-disjoint geodesic path-type counts for `(d, 2d, d + 1)` (`d = 2 .. 7`) equal
`(0, 0, 1, 4, 10, 20)`; across every dimension `d = m + 1 ≥ 1` and element count
`m + 2 ≤ n ≤ m + 6` (`1 ≤ n - d ≤ 5`), no `UniformChirotope m n` admits an end-disjoint facet
geodesic of length `(n - d) + 1`; every general-position configuration of `n ≤ d + 5` points in
`ℝ^d` has facet-ridge diameter at most `n - d`; and unconditionally — with **zero** general-
position, simplicity, interior, or external link/connectivity assumptions — **every** bounded convex
H-polytope `hPolytope A b ⊆ ℝ^d` defined by `n ≤ d + 5` linear inequalities has 1-skeleton
vertex-edge diameter at most `n - d` (and at most `d` when `n = 2d` and `d ≤ 5`). -/
@[open_question, search_keys "Klee Walkup 1967" "d-step theorem" "five-step conjecture" "unconditional Hirsch bound convex polytope"]
def KleeWalkupFiveStepTheorem : Prop :=
  (enumerateTypes 2 4 3 = [] ∧
    enumerateTypes 3 6 4 = [] ∧
    (enumerateTypes 4 8 5).length = 1 ∧
    (enumerateTypes 5 10 6).length = 4 ∧
    (enumerateTypes 6 12 7).length = 10 ∧
    (enumerateTypes 7 14 8).length = 20) ∧
  (∀ {m n : ℕ}, m + 2 ≤ n → n ≤ m + 6 →
    ∀ (C : UniformChirotope m n)
      (P : Fin (n - m + 1) → Finset (Fin n)),
      ¬ C.IsDisjointFacetGeodesic P) ∧
  (∀ {m n : ℕ}, n ≤ (m + 1) + 5 →
    ∀ {p : Fin n → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p)
      {F G : Finset (Fin n)},
      (chirotopeOfPoints hgp).IsFacet F →
      (chirotopeOfPoints hgp).IsFacet G →
      (chirotopeOfPoints hgp).ReachWithin F (n - (m + 1)) G) ∧
  (∀ {m : ℕ}, m ≤ 4 →
    ∀ {p : Fin (2 * (m + 1)) → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p)
      {F G : Finset (Fin (2 * (m + 1)))},
      (chirotopeOfPoints hgp).IsFacet F →
      (chirotopeOfPoints hgp).IsFacet G →
      (chirotopeOfPoints hgp).ReachWithin F (m + 1) G) ∧
  (∀ {m n : ℕ}, n ≤ (m + 1) + 5 →
    ∀ {A : Fin n → Fin (m + 1) → ℝ} {b : Fin n → ℝ},
      Bornology.IsBounded (hPolytope A b) →
      ∀ {u v : Fin (m + 1) → ℝ},
        u ∈ (hPolytope A b).extremePoints ℝ →
        v ∈ (hPolytope A b).extremePoints ℝ →
        EdgeReachWithin (hPolytope A b) u (n - (m + 1)) v) ∧
  (∀ {m : ℕ}, m ≤ 4 →
    ∀ {A : Fin (2 * (m + 1)) → Fin (m + 1) → ℝ} {b : Fin (2 * (m + 1)) → ℝ},
      Bornology.IsBounded (hPolytope A b) →
      ∀ {u v : Fin (m + 1) → ℝ},
        u ∈ (hPolytope A b).extremePoints ℝ →
        v ∈ (hPolytope A b).extremePoints ℝ →
        EdgeReachWithin (hPolytope A b) u (m + 1) v)

theorem kleeWalkupFiveStepTheorem_proved : KleeWalkupFiveStepTheorem :=
  ⟨⟨enumerateTypes_two, enumerateTypes_three, enumerateTypes_four_length,
      enumerateTypes_five_length, enumerateTypes_six_length, enumerateTypes_seven_length⟩,
    fun hlo hhi C P => no_disjoint_geodesic_few_facets_le_five hlo hhi C P,
    fun hhi _ hgp _ _ hF hG => few_facet_hirsch_points_le_five hhi hgp hF hG,
    fun hm _ hgp _ _ hF hG => klee_walkup_five_step_points_unconditional hm hgp hF hG,
    fun hhi _ _ hBdd _ _ hu hv => few_facet_hirsch_hPolytope_le_five hhi hBdd hu hv,
    fun hm _ _ hBdd _ _ hu hv => klee_walkup_five_step_hPolytope_unconditional hm hBdd hu hv⟩

/-! ## Open conjectures at the few-facet Hirsch frontier (beyond known `(6, 12)` and `(5, 12)`) -/

/-- **Six-Dimensional Thirteen-Facet Hirsch Conjecture (`Δ(6, 13) = 7`, smallest open Hirsch case;
Bremner–Deza–Hua–Schewe, `https://arxiv.org/abs/0911.4982`, 2013)**:
Whereas `Δ(6, 12) = 6` (`n - d = 6`) was proved by Bremner–Schewe (`https://arxiv.org/abs/0809.0915`,
2011) and `Δ(5, 12) = 7` was proved by Bremner–Deza–Hua–Schewe (2013), `Δ(6, 13) ∈ {7, 8}` remains
open. Does every general-position configuration of `13` points in `ℝ^6` have facet-ridge diameter
at most `7` (by `six_dim_thirteen_facets_points_reduction`, `six_dim_thirteen_facets_hPolytope_reduction`,
and `Δ(5, 12) = 7`, equivalent to refuting all `486` canonical `(6, 13, 8)` end-disjoint geodesic
path types and implying 1-skeleton diameter `≤ 7` for all bounded `6`-dimensional H-polytopes with
`13` linear inequalities)? -/
@[open_question, search_keys "Hirsch conjecture 13 facets" "Delta(6, 13) = 7" "Bremner Deza Hua Schewe" "few-facet polytope diameter"]
def SixDimThirteenFacetsDiameterSevenConjecture : Prop :=
  ∀ {p : Fin 13 → Fin 6 → ℝ} (hgp : InGeneralPosition p)
    {F G : Finset (Fin 13)},
    (chirotopeOfPoints hgp).IsFacet F →
    (chirotopeOfPoints hgp).IsFacet G →
    (chirotopeOfPoints hgp).ReachWithin F 7 G

/-- **Seven-Step Conjecture (`Δ(7, 14) = 7`, smallest open `d`-step case, `20` canonical `(7, 14, 8)`
path types)**:
Whereas `Δ(d, 2d) = d` is classical for `d ≤ 5` (Klee–Walkup 1967, proved unconditionally in Lean 4
above) and known for `d = 6` (`Δ(6, 12) = 6`, Bremner–Schewe 2011, `https://arxiv.org/abs/0809.0915`),
`d = 7` (`7 ≤ Δ(7, 14) ≤ 9`) remains open. Does every general-position configuration of `14` points
in `ℝ^7` have facet-ridge diameter at most `7`? -/
@[open_question, search_keys "7-step conjecture" "Delta(7, 14) = 7" "Hirsch conjecture d-step" "simplicial 7-polytope 14 vertices"]
def SevenStepFourteenFacetsConjecture : Prop :=
  ∀ {p : Fin 14 → Fin 7 → ℝ} (hgp : InGeneralPosition p)
    {F G : Finset (Fin 14)},
    (chirotopeOfPoints hgp).IsFacet F →
    (chirotopeOfPoints hgp).IsFacet G →
    (chirotopeOfPoints hgp).ReachWithin F 7 G

end TruthMines.FewFacetPolytopeDiameter
