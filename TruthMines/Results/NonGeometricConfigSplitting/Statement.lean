module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TruthMines.Results.CliqueGeometrySplitting.Statement
public import TruthMines.Results.NonGeometricConfigSplitting.Statement.BilinearWitness

/-!
# Statements for Multicolor Capped-Averaging and Directed-Overlap Splitting

Defines the directed-overlap and multicolor capped-averaging parameters (`maxInOverlap`,
`directedOverlapPinBound`, `averagingPinBound`, `nondomMaxOverlap`, `multiColorWeightedCorr`,
`multiColorWeightedWalk`), together with the six settled splitting and rank-4 `H_p(3, 4)` witness
claims.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NonGeometricConfigSplitting

open TruthMines.Results.CliqueGeometrySplitting

/-- Maximum directed in-neighborhood overlap `max_{ℓ ≠ diag} p^ℓ_{k*, k}` for color `k`. -/
def maxInOverlap {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (k : C) : ℕ :=
  ((Finset.univ : Finset C).erase cfg.diagColor).sup (fun ℓ => cfg.p ℓ (cfg.transpose k) k)

/-- Explicit pin budget for directed-overlap naive-refinement splitting. -/
noncomputable def directedOverlapPinBound (n K₀ : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else
    let B : ℝ := 64 * (((min K₀ n : ℕ) : ℝ) + 1)
    Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1

/-- Explicit `O_{h, A₀}(log n)` pin budget for general-`h` multicolor capped neighbor averaging. -/
noncomputable def averagingPinBound (h A₀ n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else (((A₀ + 2) * (2 ^ h)) ^ 250) * (Nat.floor (Real.log (n : ℝ)) + 1)

/-- Maximum nondominant overlap `Λ_k = max_{ℓ ∈ J} p^ℓ_{k, k}` relative to `domColor`. -/
def nondomMaxOverlap {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (domColor k : C) : ℕ :=
  (cfg.nondomColors domColor).sup (fun ℓ => cfg.p ℓ k k)

/-- Valency-weighted `(h - 1)`-correlation `Φ_h = ∑_{b ∈ J} (n_b / n_k) (p^b_{k, k} / μ_k)^{h - 1}`. -/
noncomputable def multiColorWeightedCorr {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (domColor k : C) (h : ℕ) : ℝ :=
  ∑ b ∈ cfg.nondomColors domColor,
    ((cfg.valency b : ℝ) / (cfg.valency k : ℝ)) *
      (((cfg.p b k k : ℝ) / (cfg.p domColor k k : ℝ)) ^ (h - 1))

/-- `(h - 1)`-weighted walk kernel `𝒦_h(x, y)` on `k`-neighbors of `(x, y)`. -/
noncomputable def multiColorWeightedWalk {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (domColor k : C) (h : ℕ) (x y : V) : ℝ :=
  (∑ p ∈ (cfg.fiber x k ×ˢ cfg.fiber y k).filter
      (fun p => cfg.color p.1 p.2 ∈ cfg.nondomColors domColor),
    (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / (cfg.p domColor k k : ℝ)) ^ (h - 1))) /
    ((cfg.valency k : ℝ) ^ 2)

/-- Symmetry-free directed-overlap naive-refinement splitting for homogeneous coherent configurations. -/
def Claim.coherentConfig_directed_overlap_splitting.{u, v} : Prop :=
  ∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) {k : C}, k ≠ cfg.diagColor →
    ∀ {K₀ : ℕ}, 1 ≤ K₀ →
      Fintype.card V * max 1 (maxInOverlap cfg k) ≤ K₀ * (cfg.valency k) ^ 2 →
      2 * maxInOverlap cfg k + 2 ≤ cfg.valency k →
      ∃ pins : List V,
        pins.length ≤ directedOverlapPinBound (Fintype.card V) K₀ ∧
        IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)

/-- General-`h` multiscale capped neighbor-averaging `O_{h, A₀}(log |V|)` splitting across
unbounded correlation `r_k → ∞`. -/
def Claim.coherentConfig_multicolor_averaging_splitting.{u, v} : Prop :=
  ∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C},
    domColor ≠ cfg.diagColor →
    cfg.transpose domColor = domColor →
    k ∈ cfg.nondomColors domColor →
    cfg.transpose k = k →
    ∀ {h A₀ : ℕ}, 2 ≤ h → 1 ≤ A₀ →
      2 * (1 + cfg.nondomDeg domColor) ≤ Fintype.card V →
      cfg.nondomDeg domColor ≤ A₀ * cfg.valency k →
      2 * maxInOverlap cfg k + 2 ≤ cfg.valency k →
      (7 : ℝ) / 8 *
        ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))) ≤
        (cfg.p domColor k k : ℝ) →
      1 / (A₀ : ℝ) ≤
        (Fintype.card V : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h) →
      (((Fintype.card V : ℝ) *
        (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h)) ^ 4) ≤
        ((A₀ : ℝ) ^ 2) +
          ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) /
            ((((A₀ + 2) * (2 ^ h) : ℕ) : ℝ) ^ 37) →
      multiColorWeightedCorr cfg domColor k h ≤
        (A₀ : ℝ) * ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) →
      ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
        (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤ (A₀ : ℝ) →
      (∀ z w : V, z ≠ w →
        multiColorWeightedWalk cfg domColor k h z w ≤
          (A₀ : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
            ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))) →
      ∃ pins : List V,
        pins.length ≤ averagingPinBound h A₀ (Fintype.card V) ∧
        IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)

/-- No non-diagonal constituent or proper nonempty symmetric fusion of `H_p(3, 4)` is an SRG. -/
def Claim.bilinear3x4Rank4PCC_fusion_not_srg : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)]
    (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S),
    S.Nonempty → S ≠ ({1, 2, 3} : Finset (Fin 4)) →
    ∀ n k ℓ μ : ℕ, ¬ (bilinear3x4FusionGraph p S h0).IsSRGWith n k ℓ μ

/-- `H_p(3, 4)` (`p ≥ 3` prime) satisfies all `(h = 6, A₀ = 256)` averaging hypotheses with
diverging correlation ratio `r_2 ≥ p - 1`. -/
def Claim.bilinear3x4Rank4PCC_satisfies_averaging_hypotheses : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], 3 ≤ p →
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    let n : ℝ := (Fintype.card (Bilinear3x4Vertex p) : ℝ)
    let pk : ℝ := (cfg.valency 2 : ℝ) / n
    let rk : ℝ := (nondomMaxOverlap cfg 3 2 : ℝ) / (cfg.p 3 2 2 : ℝ)
    2 * (1 + cfg.nondomDeg 3) ≤ Fintype.card (Bilinear3x4Vertex p) ∧
    cfg.nondomDeg 3 ≤ 256 * cfg.valency 2 ∧
    2 * maxInOverlap cfg 2 + 2 ≤ cfg.valency 2 ∧
    (7 : ℝ) / 8 * ((cfg.valency 2 : ℝ) * pk) ≤ (cfg.p 3 2 2 : ℝ) ∧
    1 / (256 : ℝ) ≤ n * (pk ^ 6) ∧
    ((n * (pk ^ 6)) ^ 4) ≤ ((256 : ℝ) ^ 2) + rk / ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 37) ∧
    multiColorWeightedCorr cfg 3 2 6 ≤ (256 : ℝ) * rk ∧
    pk * (rk ^ 2) ≤ (256 : ℝ) ∧
    (∀ z w : Bilinear3x4Vertex p, z ≠ w →
      multiColorWeightedWalk cfg 3 2 6 z w ≤ (256 : ℝ) * (pk * rk)) ∧
    ((p : ℝ) - 1 ≤ rk)

/-- `H_p(3, 4)` splits completely under `cfgWlColor` within `averagingPinBound 6 256 (p ^ 12)` pins. -/
def Claim.bilinear3x4Rank4PCC_logarithmic_splitting : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], 3 ≤ p →
    ∃ pins : List (Bilinear3x4Vertex p),
      pins.length ≤ averagingPinBound 6 256 (p ^ 12) ∧
      IsDiscrete (cfgWlColor (bilinear3x4Rank4PCC p).toEdgeConfig pins)

/-- Infinitely many primes `p ≥ M` enter the large-correlation (`r_2 > max(R, U^40)`) non-SRG
capped-averaging regime on `H_p(3, 4)` with logarithmic `cfgWlColor` splitting. -/
def Claim.bilinear3x4Rank4PCC_enters_averaging_regime : Prop :=
  ∀ (M : ℕ) (R : ℝ),
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)),
      M ≤ p ∧
      3 ≤ p ∧
      (∀ (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S),
        S.Nonempty → S ≠ ({1, 2, 3} : Finset (Fin 4)) →
        ∀ n k ℓ μ : ℕ, ¬ (bilinear3x4FusionGraph p S h0).IsSRGWith n k ℓ μ) ∧
      max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40) <
        ((nondomMaxOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ∧
      (∃ pins : List (Bilinear3x4Vertex p),
        pins.length ≤ averagingPinBound 6 256 (p ^ 12) ∧
        IsDiscrete (cfgWlColor (bilinear3x4Rank4PCC p).toEdgeConfig pins))

end TruthMines.Results.NonGeometricConfigSplitting
