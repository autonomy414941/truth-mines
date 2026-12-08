import TruthMines.Frontier
import TruthMines.TotalColoringIndependentBlowups.RegularThreshold

/-!
# Named Questions for Total Coloring and One-Factorizations of Independent Blowups

Registers the main theorems and Truszczyński's two 1983 questions for independent blowups `G[b]`
and uniform independent blowups `G(t)` (see `experiments/total-coloring-independent-blowups/README.md`).
-/

set_option autoImplicit false

namespace TruthMines.TotalColoringIndependentBlowups

/-- **Even-Multiplicity Independent Blowup Block-List and Prescribed-Base Total Coloring**
(Theorem 1): for every finite simple graph `G` and positive even vertex multiplicities `b`,
`indepBlowup G b` is `D`-block-list edge-colorable (`D = maxWeightedDeg G b`) and every proper base
vertex precoloring from `D + 2` colors extends to a proper total coloring retaining fiber colors. -/
@[open_question, search_keys "total coloring conjecture" "Behzad-Vizing" "independent blowup"
  "double graph" "block-list edge coloring" "balanced detachment"]
def EvenBlowupBlockListAndPrescribedTotalColoring : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℕ),
    (∀ v : V, 0 < b v) → (∀ v : V, Even (b v)) →
    HasBlockListEdgeColoring G b (maxWeightedDeg G b) ∧
    HasPrescribedBaseTotalExtension G b (maxWeightedDeg G b + 2)

theorem evenBlowupBlockListAndPrescribedTotalColoring_proved :
    EvenBlowupBlockListAndPrescribedTotalColoring :=
  fun _ _ _ G _ b hb_pos hb_ev =>
    ⟨even_multiplicities_hasBlockListEdgeColoring G b hb_pos hb_ev,
     even_multiplicities_hasPrescribedBaseTotalExtension G b hb_pos hb_ev⟩

/-- **Sharp Regular Uniform-Blowup Factorization and Block-List Threshold** (Theorem 2):
for `r, t ≥ 1`, universal `(r * t)`-block-list edge-colorability and universal `1`-factorability of
`uniformBlowup G t` over connected, even-order, `r`-regular finite simple graphs `G` are both
equivalent to `Even t ∨ r ≤ t * Nat.gcd r 2`. -/
@[open_question, search_keys "10.1515/dema-1983-0318" "Truszczynski 1983" "one-factorization"
  "lexicographic product" "independent blowup" "regular graph"]
def RegularUniformBlowupFactorizationThreshold : Prop :=
  ∀ (r t : ℕ), 0 < r → 0 < t →
    ((∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasBlockListEdgeColoring G (fun _ => t) (r * t)) ↔
      (Even t ∨ r ≤ t * Nat.gcd r 2)) ∧
    ((∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → Even (Fintype.card V) → G.IsRegularOfDegree r →
        HasOneFactorization (uniformBlowup G t)) ↔
      (Even t ∨ r ≤ t * Nat.gcd r 2))

theorem regularUniformBlowupFactorizationThreshold_proved :
    RegularUniformBlowupFactorizationThreshold :=
  fun _ _ hr ht => regular_blowup_threshold_iff hr ht

/-- **Truszczyński's Cubic Blowup Question** (*Demonstratio Math.* 16 (1983), p. 759):
for every finite `3`-regular simple graph `G` and every `t ≥ 2`, `uniformBlowup G t` admits a
`1`-factorization. -/
@[open_question, search_keys "10.1515/dema-1983-0318" "Truszczynski" "cubic graph"
  "one-factorization" "uniform blowup"]
def TruszczynskiCubicBlowupOneFactorizationQuestion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ),
    G.IsRegularOfDegree 3 → 2 ≤ t → HasOneFactorization (uniformBlowup G t)

theorem truszczynskiCubicBlowupOneFactorizationQuestion_proved :
    TruszczynskiCubicBlowupOneFactorizationQuestion :=
  fun _ _ _ G _ _ hreg ht => cubic_uniformBlowup_hasOneFactorization G hreg ht

/-- **Truszczyński's Converse Factorization Question** (*Demonstratio Math.* 16 (1983), p. 759):
does the existence of a single perfect matching in `uniformBlowup G t` (`t ≥ 2`) for a connected
`r`-regular simple graph `G` imply that `uniformBlowup G t` has a `1`-factorization? -/
@[open_question, search_keys "10.1515/dema-1983-0318" "Truszczynski" "perfect matching"
  "one-factorization" "five-regular counterexample"]
def TruszczynskiPerfectMatchingImpliesOneFactorizationQuestion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ),
    0 < r → 2 ≤ t → G.Connected → G.IsRegularOfDegree r →
    (∃ M, IsPerfectMatching (uniformBlowup G t) M) →
    HasOneFactorization (uniformBlowup G t)

theorem truszczynskiPerfectMatchingImpliesOneFactorizationQuestion_disproved :
    ¬ TruszczynskiPerfectMatchingImpliesOneFactorizationQuestion := by
  intro h
  obtain ⟨_, _, hconn, hreg, _, hM', hno_fac⟩ :=
    truszczynski_five_regular_three_blowup_counterexample
  exact hno_fac
    (h (Bool × Fin (lobeSize 5)) (twoLobeGraph 5) 5 3 (by decide) (by decide) hconn hreg hM')

/-- **Irregular Connected Uniform-Blowup Extension**: every connected finite simple graph `G` of
maximum degree bounded by `r ≥ 1` with at least one vertex of degree strictly less than `r`
satisfies `(r * t)`-block-list edge-colorability and `(r * t + 2)` prescribed-base total extension
whenever `Even t ∨ r ≤ t * Nat.gcd r 2` (`t ≥ 1`). -/
@[open_question, search_keys "total coloring conjecture" "independent blowup"
  "irregular connected graph" "deficiency double cover"]
def IrregularConnectedUniformBlowupColoring : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r t : ℕ),
    G.Connected → 0 < r → 0 < t →
    (∀ v : V, G.degree v ≤ r) → (∃ v₀ : V, G.degree v₀ < r) →
    (Even t ∨ r ≤ t * Nat.gcd r 2) →
    HasBlockListEdgeColoring G (fun _ => t) (r * t) ∧
    HasPrescribedBaseTotalExtension G (fun _ => t) (r * t + 2)

theorem irregularConnectedUniformBlowupColoring_proved :
    IrregularConnectedUniformBlowupColoring :=
  fun _ _ _ G _ _ _ hconn hr ht hdeg hirreg hthresh =>
    ⟨irregular_connected_blowup_hasBlockListEdgeColoring G hconn hr ht hdeg hirreg hthresh,
     irregular_connected_blowup_hasPrescribedBaseTotalExtension G hconn hr ht hdeg hirreg hthresh⟩

end TruthMines.TotalColoringIndependentBlowups
