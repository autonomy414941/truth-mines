module

public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Statement for Fractional DP-Coloring of Fan-Free Degenerate Graphs

States the universal leading constant `(4 + o_t(1)) d / log d` for fractional
DP-coloring of `d`-degenerate `K_{1,t,t}`-free graphs (`Claim.fractional_dp`),
together with its explicit finite density bound (`Claim.density`).
-/

@[expose] public noncomputable section

open Finset Real TruthMines.Core.Combinatorics
open scoped Classical

namespace TruthMines.Results.FractionalDP

/-- No complete bipartite graph with parts of size `t` inside `B`.
The two parts are automatically disjoint since the graph is loopless. -/
def Sparse {V : Type*} (G : SimpleGraph V) (t : ℕ) (B : Finset V) : Prop :=
  ∀ R ⊆ B, ∀ A ⊆ B, #R = t → #A = t → G.IsCompleteBetween R A → False

/-- Exclusion of the (not necessarily induced) complete tripartite graph
with parts of sizes `1`, `t`, `t`. -/
def FanFree {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ (x : V) (B : Finset V), (∀ j ∈ B, G.Adj x j) → Sparse G t B

/-- A `q`-fold DP-cover in the independent-list convention. Each color
has a unique host and each host has `q` colors. Edges project to base
edges, so lists are independent. Local injectivity makes the conflicts
between any two lists a matching, which may be partial or empty. -/
structure Cover {V : Type*} (G : SimpleGraph V) (q : ℕ) (W : Type*) [Fintype W] where
  H : SimpleGraph W
  host : W → V
  size : ∀ v, #(univ.filter fun i => host i = v) = q
  project : ∀ {i j}, H.Adj i j → G.Adj (host i) (host j)
  matching : ∀ {i j k}, H.Adj i j → H.Adj i k → host j = host k → j = k

def Cover.part {V W : Type*} {G : SimpleGraph V} {q : ℕ} [Fintype W]
    (C : Cover G q W) (v : V) :=
  univ.filter fun i => C.host i = v

/-- The stopping level for the mass in a monitored neighborhood. -/
def threshold (t d : ℕ) : ℝ :=
  log d - ((2 * t + 6 : ℕ) : ℝ) * log (2 * log d)

/-! ## Claims -/

/-- An explicit finite density, valid also for growing `t`. For every
sufficiently large fold, the conclusion holds for every cover. -/
def Claim.density.{u, v} : Prop :=
  ∀ {t d : ℕ} {V : Type u} [Fintype V] {G : SimpleGraph V},
    0 < d → 128 ≤ 2 * log d → 16 < threshold t d →
    Degenerate G d → FanFree G t →
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀, ∀ {W : Type v} [Fintype W] (C : Cover G q W),
      ∃ I : Finset W, C.H.IsIndepSet I ∧
        ∀ j, (q : ℝ) * ((threshold t d - 16) / (4 * d)) ≤ #(C.part j ∩ I)

/-- Dhawan, Nguyen and Rathi, Question 4.2. For every fixed `t` the
fractional DP-chromatic number is at most `(4 + o(1)) d / log d`. -/
def Claim.fractional_dp.{u, v} : Prop :=
  ∀ (t : ℕ) {ε : ℝ}, 0 < ε →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Degenerate G d → FanFree G t →
      ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ q ≥ q₀, ∀ {W : Type v} [Fintype W] (C : Cover G q W),
        ∃ I : Finset W, C.H.IsIndepSet I ∧
          ∀ j, (q : ℝ) * (log d / ((4 + ε) * d)) ≤ #(C.part j ∩ I)

end TruthMines.Results.FractionalDP
