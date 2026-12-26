module

public import Mathlib.SetTheory.Cardinal.Finite
public import TruthMines.Results.CliqueGeometrySplitting.Statement.CoherentConfig
public import TruthMines.Results.CliqueGeometrySplitting.Statement.RookBishop

/-!
# Statements for Finite Clique-Geometry Emergence and Naive-Refinement Splitting

Registers the five settled finite splitting and dichotomy claims for point-regular clique
geometries and arbitrary-rank primitive coherent configurations, together with the rank-4
rook–bishop witness family `rookBishopPCC`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CliqueGeometrySplitting

/-- Decoupled 3-pin naive color-refinement splitting for any point-regular clique geometry with
point degree `m ≥ 3` and minimum line size `t_min ≥ 2 m^2 + 3`. -/
def Claim.pointRegularCliqueGeometry_exists_discrete_pins.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m t_min : ℕ},
    PointRegularCliqueGeometry G m t_min →
    3 ≤ m → 2 * m ^ 2 + 3 ≤ t_min →
    ∃ pins : List V,
      pins.length ≤ cliqueGeomPinBound (Fintype.card V) t_min ∧
      IsDiscrete (wlColor G pins)

/-- Self-contained finite high-`λ` dichotomy for arbitrary-rank primitive coherent configurations
relative to any symmetric non-diagonal reference color `domColor`. -/
def Claim.pcc_high_lambda_dichotomy.{u, v} : Prop :=
  ∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C),
    domColor ≠ cfg.diagColor →
    ∀ (hDomSymm : cfg.transpose domColor = domColor),
    ∀ {lam_min : ℕ},
      32 ≤ lam_min →
      (∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i) →
      64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2 →
      8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4 →
      (Fintype.card C = 3 ∧
        IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm)) ∨
      ∃ pins : List V,
        pins.length ≤ pccHighLambdaPinBound (Fintype.card V) lam_min ∧
        IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)

/-- Automorphism-group cardinality corollary of `pcc_high_lambda_dichotomy`. -/
def Claim.pcc_high_lambda_card_aut_dichotomy.{u, v} : Prop :=
  ∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C),
    domColor ≠ cfg.diagColor →
    ∀ (hDomSymm : cfg.transpose domColor = domColor),
    ∀ {lam_min : ℕ},
      32 ≤ lam_min →
      (∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i) →
      64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2 →
      8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4 →
      (Fintype.card C = 3 ∧
        IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm)) ∨
      Nat.card (ConfigAut cfg.toEdgeConfig) ≤
        (Fintype.card V) ^ pccHighLambdaPinBound (Fintype.card V) lam_min

/-- `μ`-free form of `pcc_high_lambda_dichotomy` via the exact finite bound `n_1 μ ≤ ρ(ρ - 1)`. -/
def Claim.pcc_high_lambda_dichotomy_of_nondomDeg.{u, v} : Prop :=
  ∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C),
    domColor ≠ cfg.diagColor →
    ∀ (hDomSymm : cfg.transpose domColor = domColor),
    ∀ {lam_min : ℕ},
      32 ≤ lam_min →
      (∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i) →
      64 * (cfg.nondomDeg domColor) ^ 3 ≤
        (Fintype.card V - 1 - cfg.nondomDeg domColor) * lam_min ^ 2 →
      8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4 →
      (Fintype.card C = 3 ∧
        IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm)) ∨
      ∃ pins : List V,
        pins.length ≤ pccHighLambdaPinBound (Fintype.card V) lam_min ∧
        IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)

/-- Non-vacuous rank-4 witness: for every `k ≥ 2050`, `rookBishopPCC k` splits completely under
naive 1-dimensional configuration refinement within `pccHighLambdaPinBound ((2k + 1)²) (2k + 1)`
individualizations. -/
def Claim.rookBishopPCC_exists_discrete_pins : Prop :=
  ∀ (k : ℕ) (hk : 2050 ≤ k),
    ∃ pins : List (RookBishopVertex k),
      pins.length ≤ pccHighLambdaPinBound ((2 * k + 1) ^ 2) (2 * k + 1) ∧
      IsDiscrete (cfgWlColor (rookBishopPCC k (by omega)).toEdgeConfig pins)

end TruthMines.Results.CliqueGeometrySplitting
