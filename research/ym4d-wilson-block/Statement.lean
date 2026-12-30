module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath.Kernel

/-!
# Cubical SU(2) boundary influence with variable plaquette strengths

The specification uses the fundamental Wilson defect, the positive-link convention
and normalized product Haar. The four links with the same tail are one Hamming site.
The side n cube sits two lattice units inside a padded torus so no local interaction
wraps across the block. Only faces incident on variable links enter the density.

These claims concern robustness to changing individual strengths. Neither claim
asserts an obstruction for constant homogeneous strengths.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.YangMills4DBlockInfluence

open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped Classical

def extent (n : ℕ) : Fin 4 → ℕ := fun _ => n + 4

instance extent_ne (n : ℕ) (j : Fin 4) : NeZero (extent n j) :=
  ⟨by unfold extent; omega⟩

abbrev Site (n : ℕ) := Site4D (extent n)
abbrev Edge (n : ℕ) := Link4D (extent n)
abbrev Face (n : ℕ) := Plaquette4D (extent n)
abbrev Field (n : ℕ) := GaugeConfig 2 (extent n)

def sites (n : ℕ) : Finset (Site n) :=
  Finset.univ.filter fun x => ∀ j, 2 ≤ (x j).val ∧ (x j).val < n + 2

def block (n : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1 ∈ sites n

def exteriorSites (n : ℕ) : Finset (Site n) :=
  (collarLinks (block n)).image Prod.fst

variable {n : ℕ}

/-- Real part of the normalized fundamental trace, in [-1,1]. -/
def reading (p : Face n) (U : Field n) : ℝ :=
  1 - WilsonPolymer.plaquetteActionDefect U p

def supportSites (p : Face n) : Finset (Site n) :=
  (plaquetteEdgeSet p).image Prod.fst

def weight (J : Face n → ℝ) (U : Field n) : ℝ :=
  Real.exp (-(∑ p ∈ WilsonPolymer.sourceFaces (block n),
    J p * WilsonPolymer.plaquetteActionDefect U p))

/-- Resample the block with the specified exterior. Unused Haar coordinates integrate to one. -/
def expect (J : Face n → ℝ) (η : Field n) (f : Field n → ℝ) : ℝ :=
  (∫ V : Field n, weight J (spliceConfig (block n) V η) *
    f (spliceConfig (block n) V η) ∂(configHaar 2 (extent n))) /
  (∫ V : Field n, weight J (spliceConfig (block n) V η) ∂(configHaar 2 (extent n)))

/-- Disagreement at a site counts once regardless of the number of changed directions. -/
def hamming (U V : Field n) : ℝ :=
  (((sites n).filter (fun x => ∃ j : Fin 4, U (x,j) ≠ V (x,j))).card : ℝ)

/-- On the compact field space, continuous real tests determine both probability marginals. -/
def IsCoupling (J : Face n → ℝ) (η ξ : Field n)
    (π : Measure (Field n × Field n)) : Prop :=
  IsProbabilityMeasure π ∧
  ∀ f : Field n → ℝ, Continuous f →
    (∫ z, f z.1 ∂π) = expect J η f ∧ (∫ z, f z.2 ∂π) = expect J ξ f

def cost (J : Face n → ℝ) (η ξ : Field n) : ℝ :=
  sInf {r : ℝ | ∃ π : Measure (Field n × Field n), IsCoupling J η ξ π ∧
    r = ∫ z, hamming z.1 z.2 ∂π}

/-- A common binary coupling pattern for the pair, allowed to vary with the tested site. -/
def binaryInfluence (b : ℝ) (y : Site n) : ℝ :=
  sSup {r : ℝ | ∃ (J : Face n → ℝ) (η ξ : Field n),
    (∀ p, J p = 0 ∨ J p = b) ∧ (∀ e : Edge n, e.1 ≠ y → η e = ξ e) ∧
    r = cost J η ξ}

def binaryQ (n : ℕ) (b : ℝ) : ℝ :=
  (∑ y ∈ exteriorSites n, binaryInfluence b y) / (n : ℝ)^4

/-- A fixed sparse set of exceptions and a common reference exterior work for all the
sources and all the targets. The small exceptional strengths can be strictly positive. -/
def Claim.volumeResponse : Prop :=
  ∀ n : ℕ, 2^26 ≤ n →
    ∃ (H : Finset (Face n)) (Y : Finset (Site n)) (P : Finset (Face n))
        (η : Field n) (ξ : Site n → Field n),
      H ⊆ WilsonPolymer.sourceFaces (block n) ∧ 2^69 * H.card ≤ n^4 ∧
      Y ⊆ exteriorSites n ∧ Y.card = (n / 2^26)^3 ∧
      (∀ y ∈ Y, (y 3).val = 1 ∧ ξ y (y,0) ≠ η (y,0) ∧
        ∀ e : Edge n, e ≠ (y,0) → ξ y e = η e) ∧
      P.card = (n / 2^26)^4 ∧
      (∀ p ∈ P, p.1.2.1 = 0 ∧ p.1.2.2 = 1 ∧ supportSites p ⊆ sites n) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (supportSites p) (supportSites q)) ∧
      ∀ b : ℝ, 2^80 ≤ b → ∀ J : Face n → ℝ,
        (∀ p ∈ H, 0 ≤ J p ∧ J p ≤ 1 / (n : ℝ)^4) → (∀ p ∉ H, J p = b) →
        ∀ y ∈ Y, ∀ p ∈ P,
          9 / 10 < expect J (ξ y) (reading p) - expect J η (reading p)

/-- Uniform failure of the site-Hamming criterion even with strengths restricted to zero
and b. The bound uses the full block-volume normalization. -/
def Claim.cubicBlockObstruction : Prop :=
  ∀ b : ℝ, 2^224 ≤ b → ∀ n : ℕ, 2 ≤ n →
    max 2 ((n : ℝ)^3 / 2^191) ≤ binaryQ n b

end TruthMines.Results.YangMills4DBlockInfluence
