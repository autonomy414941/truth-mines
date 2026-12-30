module

public import Mathlib.Analysis.Calculus.Deriv.Basic

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath.Kernel

/-!
# SU(2) block influence, replica bounds and homogeneous surface order

The specification uses the fundamental Wilson defect, the positive-link convention
and normalized product Haar. The four links with the same tail are one Hamming site.
Both cube conventions use a padded torus so no local interaction wraps. The
site-block density omits faces that are constant under resampling. The homogeneous
fixed-boundary density retains every positive face contained in the closed cube.

The first six claims concern variable plaquette strengths. The last one
concerns homogeneous cubes and tori with prescribed links, including the
gauge-invariant covariance of two actual elementary Wilson plaquettes. None of the claims
asserts a lower bound on the unmodified periodic replica excess.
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

namespace Sheet

/-- Four colors encode b, the positive floor, one and a tunable cap strength.
Only the first sixteen values in each of x and y can have a non-bulk color.
Each z,t period has 32 sites. -/
abbrev Pattern := (Fin 4 → ℕ) → Fin 4 → Fin 4 → Fin 4

def color (P : Pattern) (x : Fin 4 → ℤ) (i j : Fin 4) : Fin 4 :=
  if 0 ≤ x 0 ∧ x 0 < 16 ∧ 0 ≤ x 1 ∧ x 1 < 16 then
    P (fun a => (x a % 32).toNat) i j
  else 0

def caps (P : Pattern) : Prop :=
  ∀ (x : Fin 4 → ℤ) (i j : Fin 4), i < j →
    (color P x i j = 3 ↔
      i = 0 ∧ j = 1 ∧ x 0 = 8 ∧ x 1 = 8 ∧ x 2 % 16 = 8 ∧ x 3 % 16 = 8)

def coupling (b h : ℝ) (c : Fin 4) : ℝ :=
  if c = 0 then b else if c = 1 then 1 / 2^24 else if c = 2 then 1 else h

def localStrengths (P : Pattern) (b h : ℝ) (d : Fin 4 → ℤ) (p : Face n) : ℝ :=
  coupling b h (color P (fun a => ((p.1.1 a).val : ℤ) + d a) p.1.2.1 p.1.2.2)

def influence (P : Pattern) (b h : ℝ) (y : Site n) : ℝ :=
  sSup {r : ℝ | ∃ (d : Fin 4 → ℤ) (η ξ : Field n),
    (∀ e : Edge n, e.1 ≠ y → η e = ξ e) ∧
    r = cost (localStrengths P b h d) η ξ}

def blockQ (P : Pattern) (b h : ℝ) (n : ℕ) : ℝ :=
  (∑ y ∈ exteriorSites n, influence P b h y) / (n : ℝ)^4

def shape (L m : ℕ) (i : Fin 4) : ℕ := if i = 3 then m else L

instance shape_ne (L m : ℕ) [NeZero L] [NeZero m] (i : Fin 4) :
    NeZero (shape L m i) := by
  unfold shape
  split <;> infer_instance

abbrev Twist := Fin 4 → Bool

def twists : Finset Twist := Finset.univ.filter fun g => g 3 = false

variable {L m : ℕ} [NeZero L] [NeZero m]

def plaquetteColor (P : Pattern) (p : Plaquette4D (shape L m)) : Fin 4 :=
  color P (fun a => ((p.1.1 a).val : ℤ)) p.1.2.1 p.1.2.2

/-- Electric twist on temporal faces at the joint spatial and temporal seam. -/
def flux (g : Twist) (p : Plaquette4D (shape L m)) : ℝ :=
  if p.1.2.2 = 3 ∧ g p.1.2.1 = true ∧
    (p.1.1 p.1.2.1).val + 1 = L ∧ (p.1.1 3).val + 1 = m then -1 else 1

def defect (g : Twist) (U : GaugeConfig 2 (shape L m)) (p : Plaquette4D (shape L m)) : ℝ :=
  1 - flux g p * (1 - WilsonPolymer.plaquetteActionDefect U p)

def twisted (P : Pattern) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] (g : Twist) : ℝ :=
  ∫ U : GaugeConfig 2 (shape L m), Real.exp (-(∑ p : Plaquette4D (shape L m),
    coupling b h (plaquetteColor P p) * defect g U p)) ∂(configHaar 2 (shape L m))

def Z (P : Pattern) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  twisted P b h L m (fun _ => false)

def Z₀ (P : Pattern) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  (∑ g ∈ twists, twisted P b h L m g) / 8

def replica (P : Pattern) (b h : ℝ) (k : ℕ) [NeZero k] : Prop :=
  let c := 2 - 48 * Real.exp (-b / 2^37)
  c * Z P b h (16*k) (16*k) ≤ (Z P b h (16*k) (8*k))^2 ∧
  c * Z₀ P b h (16*k) (64*k) ≤ (Z₀ P b h (16*k) (32*k))^2

def complexStrength (b : ℝ) (h : ℂ) (c : Fin 4) : ℂ :=
  if c = 3 then h else (coupling b 0 c : ℂ)

def twistedComplex (P : Pattern) (b : ℝ) (L m : ℕ) [NeZero L] [NeZero m]
    (g : Twist) (h : ℂ) : ℂ :=
  ∫ U : GaugeConfig 2 (shape L m), Complex.exp (-(∑ p : Plaquette4D (shape L m),
    complexStrength b h (plaquetteColor P p) * (defect g U p : ℂ))) ∂(configHaar 2 (shape L m))

def partition (P : Pattern) (b : ℝ) (L m : ℕ) [NeZero L] [NeZero m]
    (projected : Bool) (h : ℂ) : ℂ :=
  if projected then (∑ g ∈ twists, twistedComplex P b L m g h) / 8
  else twistedComplex P b L m (fun _ => false) h

def pinch (P : Pattern) (b h : ℝ) (k : ℕ) [NeZero k] (projected : Bool) : Prop :=
  let F := partition P b (16*k) (64*k) projected
  ∃ z : ℂ, ‖(4 * (k : ℂ)^2) * (z - (h : ℂ)) - Complex.I * (Real.pi : ℂ) / 2‖ < 1 / 2^14 ∧
    F z = 0 ∧ deriv F z ≠ 0 ∧ partition P b (16*k) (32*k) projected z ≠ 0

end Sheet

open Sheet

/-- One fixed four-color pattern for all bulk strengths and sizes.
The common calibration for the two replica inequalities also centers a projected zero.
The ordinary zero can use a different calibration. -/
def Claim.positiveSheet : Prop :=
  ∃ P : Pattern, caps P ∧ ∀ b : ℝ, 2^80 ≤ b →
    (∃ h : ℝ, 1 / 64 ≤ h ∧ h ≤ 2 ∧ ∀ n : ℕ, 1 ≤ n → 1 ≤ blockQ P b h n) ∧
    ∀ j : ℕ, 6 ≤ j →
      (∃ h : ℝ, 1 / 64 ≤ h ∧ h ≤ 2 ∧ replica P b h (2^j) ∧ pinch P b h (2^j) true) ∧
      (∃ h : ℝ, 1 / 64 ≤ h ∧ h ≤ 2 ∧ pinch P b h (2^j) false)

namespace TwoStrength

/-- Tie the cap and all neighboring faces to the same h.
The auxiliary connector now has the full bulk strength. -/
def soft (c : Fin 4) : Prop := c = 1 ∨ c = 3

def value (b h : ℝ) (c : Fin 4) : ℝ := if soft c then h else b

def strictlyInside (P : Pattern) : Prop :=
  ∀ (x : Fin 4 → ℤ) (i j : Fin 4), i < j → soft (color P x i j) →
    0 < x 0 ∧ x 0 < 15 ∧ 0 < x 1 ∧ x 1 < 15

def localJ (P : Pattern) (b h : ℝ) (d : Fin 4 → ℤ) (p : Face n) : ℝ :=
  value b h (color P (fun a => ((p.1.1 a).val : ℤ) + d a) p.1.2.1 p.1.2.2)

def influenceAt (P : Pattern) (b h : ℝ) (y : Site n) : ℝ :=
  sSup {r : ℝ | ∃ (d : Fin 4 → ℤ) (η ξ : Field n),
    (∀ e : Edge n, e.1 ≠ y → η e = ξ e) ∧
    r = cost (localJ P b h d) η ξ}

def Q (P : Pattern) (b h : ℝ) (n : ℕ) : ℝ :=
  (∑ y ∈ exteriorSites n, influenceAt P b h y) / (n : ℝ)^4

def integral (P : Pattern) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] (g : Twist) : ℝ :=
  ∫ U : GaugeConfig 2 (shape L m), Real.exp (-(∑ p : Plaquette4D (shape L m),
    value b h (plaquetteColor P p) * defect g U p)) ∂(configHaar 2 (shape L m))

def full (P : Pattern) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  integral P b h L m (fun _ => false)

def neutral (P : Pattern) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  (∑ g ∈ twists, integral P b h L m g) / 8

def ratios (P : Pattern) (b h : ℝ) (k : ℕ) [NeZero k] : Prop :=
  let c := 2 - 48 * Real.exp (-b / 2^37)
  c * full P b h (16*k) (16*k) ≤ (full P b h (16*k) (8*k))^2 ∧
  c * neutral P b h (16*k) (64*k) ≤ (neutral P b h (16*k) (32*k))^2

def inWindow (b h : ℝ) : Prop :=
  Real.log b / 2^24 ≤ h ∧ h ≤ 2^24 * Real.log b ∧ 0 < h ∧ h < b

end TwoStrength

/-- One fixed exceptional set, with all its strengths tied to one number.
Even the smaller of the two couplings grows without bound. -/
def Claim.twoStrengthSheet : Prop :=
  ∃ P : Pattern, caps P ∧ TwoStrength.strictlyInside P ∧ ∀ b : ℝ, 2^32768 ≤ b →
    (∃ h : ℝ, TwoStrength.inWindow b h ∧ ∀ n : ℕ, 1 ≤ n → 1 ≤ TwoStrength.Q P b h n) ∧
    ∀ j : ℕ, 6 ≤ j →
      ∃ h : ℝ, TwoStrength.inWindow b h ∧ TwoStrength.ratios P b h (2^j)

namespace Tube

/-- The mask has a fixed spatial cross-section. Its last argument as a
coordinate is always reduced modulo 32. Outside this box all faces have b. -/
abbrev Mask := (Fin 4 → ℤ) → Fin 4 → Fin 4 → Bool

def onTube (A : Mask) (x : Fin 4 → ℤ) (i j : Fin 4) : Prop :=
  0 < x 0 ∧ x 0 < 15 ∧ 0 < x 1 ∧ x 1 < 15 ∧ 0 < x 2 ∧ x 2 < 2^49 - 1 ∧
    A (Function.update x 3 (x 3 % 32)) i j = true

def fieldStrength (A : Mask) (b h : ℝ) (x : Fin 4 → ℤ) (i j : Fin 4) : ℝ :=
  if onTube A x i j then h else b

def localJ (A : Mask) (b h : ℝ) (d : Fin 4 → ℤ) (p : Face n) : ℝ :=
  fieldStrength A b h (fun a => ((p.1.1 a).val : ℤ) + d a) p.1.2.1 p.1.2.2

def influenceAt (A : Mask) (b h : ℝ) (y : Site n) : ℝ :=
  sSup {r : ℝ | ∃ (d : Fin 4 → ℤ) (η ξ : Field n),
    (∀ e : Edge n, e.1 ≠ y → η e = ξ e) ∧ r = cost (localJ A b h d) η ξ}

def Q (A : Mask) (b h : ℝ) (n : ℕ) : ℝ :=
  (∑ y ∈ exteriorSites n, influenceAt A b h y) / (n : ℝ)^4

def integral (A : Mask) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] (g : Twist) : ℝ :=
  ∫ U : GaugeConfig 2 (shape L m), Real.exp (-(∑ p : Plaquette4D (shape L m),
    fieldStrength A b h (fun i => ((p.1.1 i).val : ℤ)) p.1.2.1 p.1.2.2 * defect g U p))
      ∂(configHaar 2 (shape L m))

def full (A : Mask) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  integral A b h L m (fun _ => false)

def neutral (A : Mask) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  (∑ g ∈ twists, integral A b h L m g) / 8

def ratios (A : Mask) (b h : ℝ) (L m : ℕ) [NeZero L] [NeZero m] : Prop :=
  let c := 2 - 48 * Real.exp (-b / 2^37)
  c * full A b h L (2*m) ≤ (full A b h L m)^2 ∧
  c * neutral A b h L (2*m) ≤ (neutral A b h L m)^2

end Tube

/-- At the same two growing strengths the time-like tube defeats both
trace bounds for every listed length and the Hamming test with fixed margin. -/
def Claim.lineDefect : Prop :=
  ∃ A : Tube.Mask, ∀ b : ℝ, 2^32768 ≤ b →
    ∀ j : ℕ, 50 ≤ j → (2 : ℝ)^j ≤ Real.exp (4*b) →
      ∃ (h : ℝ) (T : ℕ), Real.log b / 2^24 ≤ h ∧ h ≤ 2^26 * Real.log b ∧
        0 < h ∧ h < b ∧ (∃ r : ℕ, T = 2^r) ∧
        Real.exp (32*b) / 2 < (T : ℝ) ∧ (T : ℝ) ≤ Real.exp (32*b) ∧
        (∀ m : ℕ, ∀ [NeZero m], 32 ∣ m → 2*m ≤ T → Tube.ratios A b h (2^j) m) ∧
        ∀ n : ℕ, 1 ≤ n → 2*n ≤ 2^j →
          1 - (n : ℝ)^4 * Real.exp (-32*b) ≤ Tube.Q A b h n

namespace Tube

def complexJ (A : Mask) (b : ℝ) (z : ℂ) (x : Fin 4 → ℤ) (i j : Fin 4) : ℂ :=
  if onTube A x i j then z else b

def complexIntegral (A : Mask) (b : ℝ) (L m : ℕ) [NeZero L] [NeZero m] (g : Twist) (z : ℂ) : ℂ :=
  ∫ U : GaugeConfig 2 (shape L m), Complex.exp (-(∑ p : Plaquette4D (shape L m),
    complexJ A b z (fun i => ((p.1.1 i).val : ℤ)) p.1.2.1 p.1.2.2 * (defect g U p : ℂ)))
      ∂(configHaar 2 (shape L m))

def analyticZ (A : Mask) (b : ℝ) (L m : ℕ) [NeZero L] [NeZero m]
    (projected : Bool) (z : ℂ) : ℂ :=
  if projected then (∑ g ∈ twists, complexIntegral A b L m g z) / 8
  else complexIntegral A b L m (fun _ => false) z

variable {L m : ℕ} [NeZero L] [NeZero m]

def testIntegral (A : Mask) (b h : ℝ) (g : Twist) (f : GaugeConfig 2 (shape L m) → ℝ) : ℝ :=
  ∫ U : GaugeConfig 2 (shape L m), Real.exp (-(∑ p : Plaquette4D (shape L m),
    fieldStrength A b h (fun i => ((p.1.1 i).val : ℤ)) p.1.2.1 p.1.2.2 * defect g U p)) * f U
      ∂(configHaar 2 (shape L m))

def mean (A : Mask) (b h : ℝ) (projected : Bool) (f : GaugeConfig 2 (shape L m) → ℝ) : ℝ :=
  if projected then (∑ g ∈ twists, testIntegral A b h g f) / (8 * neutral A b h L m)
  else testIntegral A b h (fun _ => false) f / full A b h L m

def softFace (A : Mask) (p : Plaquette4D (shape L m)) : Prop :=
  onTube A (fun i => ((p.1.1 i).val : ℤ)) p.1.2.1 p.1.2.2

def traceAt (p : Plaquette4D (shape L m)) (U : GaugeConfig 2 (shape L m)) : ℝ :=
  1 - WilsonPolymer.plaquetteActionDefect U p

/-- Individual plaquettes at almost antipodal times retain a fixed
positive covariance for the calibrated periodic profile. -/
def pair (A : Mask) (b h : ℝ) (L : ℕ) [NeZero L] (projected : Bool) : Prop :=
  ∃ p q : Plaquette4D (shape L (4*L)), softFace A p ∧ softFace A q ∧
    (p.1.1 3).val + 2*L ≤ (q.1.1 3).val + 16 ∧
    (q.1.1 3).val ≤ (p.1.1 3).val + 2*L + 16 ∧
    1 / 2^42 < mean A b h projected (fun U => traceAt p U * traceAt q U) -
      mean A b h projected (traceAt p) * mean A b h projected (traceAt q)

/-- Every softened face has the same complex parameter in both integrals. -/
def simpleZero (A : Mask) (b d ε : ℝ) (k : ℕ) [NeZero k] (projected : Bool) : Prop :=
  let L := 2*k
  let F := analyticZ A b (2*k) (4*(2*k)) projected
  ∃ (h : ℝ) (z : ℂ), Real.log b / 2^32 ≤ h ∧ h ≤ 2^26 * Real.log b ∧
    |h / Real.log b - 1/d| < ε ∧
    ‖2^42 * (L : ℂ) * (z - (h : ℂ)) - Complex.I * (Real.pi : ℂ) / (d : ℂ)‖ < ε ∧
    F z = 0 ∧ deriv F z ≠ 0 ∧ analyticZ A b (2*k) (2*(2*k)) projected z ≠ 0 ∧
    pair A b h (2*k) projected ∧
    (projected = true →
      let c := 2 - 48 * Real.exp (-b / 2^37)
      c * full A b h (2*k) (2*k) ≤ (full A b h (2*k) k)^2 ∧
      c * neutral A b h (2*k) (4*(2*k)) ≤ (neutral A b h (2*k) (2*(2*k)))^2)

end Tube

/-- The filled rectangular tube has an uncancelled simple zero on the
common scalar interpolation. Its calibration and scaled location have limits. -/
def Claim.commonParameterZeros : Prop :=
  ∃ (A : Tube.Mask) (d : ℝ), 2 ≤ d ∧ d ≤ 2^21 ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 50 ≤ N ∧
    ∀ b : ℝ, 2^32768 ≤ b → (N : ℝ) ≤ b →
      ∀ j : ℕ, N ≤ j → (2 : ℝ)^j ≤ Real.exp (4*b) →
        ∀ projected : Bool, Tube.simpleZero A b d ε (2^(j-1)) projected

namespace Cube

/-- Positive links of the cube with vertices 1,...,n+1 in each coordinate. -/
def links (n : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e =>
    (∀ j, 1 ≤ (e.1 j).val ∧ (e.1 j).val ≤ n+1) ∧ (e.1 e.2).val ≤ n

/-- Both endpoints lie in a common boundary face. Normal links into the
interior are free. -/
def boundary (n : ℕ) : Finset (Edge n) :=
  (links n).filter fun e =>
    ∃ j, j ≠ e.2 ∧ ((e.1 j).val = 1 ∨ (e.1 j).val = n+1)

def bottom (n : ℕ) : Finset (Edge n) :=
  (boundary n).filter fun e => (e.1 3).val = 1 ∧ e.2 ≠ 3

def faces (n : ℕ) : Finset (Face n) :=
  Finset.univ.filter fun p => plaquetteEdgeSet p ⊆ links n

/-- A single spatially periodic pinned bottom, common to all cube sizes
and all inverse couplings. Coordinates are shifted by one in this embedding. -/
abbrev Pinned := Fin 10 → Fin 10 → Fin 10 → Fin 4 → SUN 2

def index (a : ℕ) : Fin 10 := ⟨a % 10, Nat.mod_lt _ (by decide)⟩

def matchesPin (P : Pinned) (η : Field n) : Prop :=
  ∀ e ∈ bottom n, η e = P (index ((e.1 0).val - 1)) (index ((e.1 1).val - 1))
    (index ((e.1 2).val - 1)) e.2

def fixed (η U : Field n) : Field n :=
  spliceConfig (links n \ boundary n) U η

def density (b : ℝ) (U : Field n) : ℝ :=
  Real.exp (-(b * ∑ p ∈ faces n, WilsonPolymer.plaquetteActionDefect U p))

def mean (b : ℝ) (η : Field n) (f : Field n → ℝ) : ℝ :=
  (∫ U : Field n, density b (fixed η U) * f (fixed η U) ∂(configHaar 2 (extent n))) /
  (∫ U : Field n, density b (fixed η U) ∂(configHaar 2 (extent n)))

def cov (b : ℝ) (η : Field n) (f g : Field n → ℝ) : ℝ :=
  mean b η (fun U => f U * g U) - mean b η f * mean b η g

/-- Replacing e by a constant unit quaternion before taking the normalized
plaquette trace gives the corresponding component of the three-link staple. -/
def staple (e : Edge n) (p : Face n) (h : SUN 2) (U : Field n) : ℝ :=
  reading p (Function.update U e h)

def middle (e : Edge n) : Prop :=
  e ∈ bottom n ∧ e.2 = 0 ∧ ∀ j : Fin 4, j ≠ 3 →
    n + 4 ≤ 4 * (e.1 j).val ∧
    4 * ((e.1 j).val + if j = e.2 then 1 else 0) ≤ 3*n + 4

def twiceMidpoint (e : Edge n) (j : Fin 4) : ℕ :=
  2 * (e.1 j).val + if j = e.2 then 1 else 0

def apart (e u : Edge n) : Prop :=
  ∃ j : Fin 4, n + 2 * twiceMidpoint e j ≤ 2 * twiceMidpoint u j ∨
    n + 2 * twiceMidpoint u j ≤ 2 * twiceMidpoint e j

end Cube

/-- Homogeneous obstruction to uniform decay for arbitrary fixed boundary
conditions. All faces have the same b. The distant observable uses one
plaquette, and the near one can be used also in the finite-change test. -/
def Cube.obstruction (P : Cube.Pinned) : Prop :=
  ∀ b : ℝ, 2^32768 ≤ b → ∀ n : ℕ, 16 ≤ n →
    ∃ (e u : Edge n) (p q : Face n) (h k : SUN 2) (η ξ δ : Field n),
      Cube.middle e ∧ u ∈ Cube.boundary n ∧ u ∉ Cube.bottom n ∧ Cube.apart e u ∧
      p ∈ Cube.faces n ∧ e ∈ plaquetteEdgeSet p ∧ p.1.2.2 = 3 ∧
      q ∈ Cube.faces n ∧ u ∈ plaquetteEdgeSet q ∧
      Cube.matchesPin P η ∧ Cube.matchesPin P ξ ∧ Cube.matchesPin P δ ∧
      1 / 5 < |Cube.mean b η (Cube.staple e p h) - Cube.mean b ξ (Cube.staple e p h)| ∧
      1 / (1024 * b * (n : ℝ)^3) <
        |Cube.cov b δ (Cube.staple e p h) (Cube.staple u q k)|

/-- Keep every bottom link of the pin except the prescribed test link.
The value substituted there is still an element of SU(2). -/
def Cube.matchesExcept (P : Cube.Pinned) (e : Edge n) (η : Field n) : Prop :=
  ∀ u ∈ Cube.bottom n, u ≠ e →
    η u = P (Cube.index ((u.1 0).val - 1)) (Cube.index ((u.1 1).val - 1))
      (Cube.index ((u.1 2).val - 1)) u.2

/-- The actual elementary plaquette traces violate uniform exponential
decay. The same bottom face works in the finite-change and covariance tests. -/
def Cube.plaquetteObstruction (P : Cube.Pinned) : Prop :=
  ∀ b : ℝ, 2^32768 ≤ b → ∀ n : ℕ, 16 ≤ n →
    ∀ e : Edge n, Cube.middle e →
    ∃ (u : Edge n) (p q : Face n) (η ξ δ : Field n),
      u ∈ Cube.boundary n ∧ u ∉ Cube.bottom n ∧ Cube.apart e u ∧
      p ∈ Cube.faces n ∧ e ∈ plaquetteEdgeSet p ∧ p.1.2.2 = 3 ∧
      q ∈ Cube.faces n ∧ u ∈ plaquetteEdgeSet q ∧
      Cube.matchesExcept P e η ∧ Cube.matchesExcept P e ξ ∧ Cube.matchesExcept P e δ ∧
      η e = ξ e ∧ ξ e = δ e ∧
      Real.exp (-2*b) / 2^24 <
        |Cube.mean b η (reading p) - Cube.mean b ξ (reading p)| ∧
      Real.exp (-4*b) / (2^44 * (n : ℝ)^3) <
        |Cube.cov b δ (reading p) (reading q)|

namespace Wall

/-- Time is the old third tangential direction. The third spatial direction
now crosses the prescribed walls. Phase 3 follows the seam at phase 2. -/
def freeze (P : Cube.Pinned) (d : ℕ) {L m : ℕ} [NeZero L] [NeZero m]
    (U : GaugeConfig 2 (shape L m)) : GaugeConfig 2 (shape L m) := fun e =>
  if (e.1 2).val % d = 0 ∧ e.2 ≠ 2 then
    P (Cube.index (e.1 0).val) (Cube.index (e.1 1).val)
      (Cube.index ((e.1 3).val + 3)) (if e.2 = 3 then 2 else e.2)
  else U e

/-- All faces, including faces entirely on a prescribed wall, have strength b. -/
def twistedIntegral (P : Cube.Pinned) (b : ℝ) (d L m : ℕ) [NeZero L] [NeZero m]
    (g : Twist) : ℝ :=
  ∫ U : GaugeConfig 2 (shape L m), Real.exp (-(b * ∑ p : Plaquette4D (shape L m),
    defect g (freeze P d U) p)) ∂(configHaar 2 (shape L m))

def ordinary (P : Cube.Pinned) (b : ℝ) (d L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  twistedIntegral P b d L m (fun _ => false)

def normalEven (P : Cube.Pinned) (b : ℝ) (d L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  (ordinary P b d L m + twistedIntegral P b d L m (fun i => decide (i = 2))) / 2

def average (P : Cube.Pinned) (b : ℝ) (d L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  (∑ g ∈ twists, twistedIntegral P b d L m g) / 8

/-- Both time lengths use exactly the same frozen tangential links.
The eight-twist average is specified as an integral, independently of whether
a given center flip preserves the boundary data. -/
def obstruction (P : Cube.Pinned) : Prop :=
  ∀ b : ℝ, 2^32768 ≤ b →
  ∀ (s d L m : ℕ) [NeZero L] [NeZero m],
    5 * 2^2100 ∣ L → L = s * d → 2 ∣ d → 2 * (2^96 + 1) + 4 ≤ d →
    (∃ j : ℕ, 2*m = L * 2^j) →
    2 * (m : ℝ) ≤ Real.exp (b * (L : ℝ)^2 / 2^2057) →
    let r := 2 - 4 * Real.exp (-b / 2^2056)
    r^s * ordinary P b d L (2*m) ≤ (ordinary P b d L m)^2 ∧
    r^s * normalEven P b d L (2*m) ≤ (normalEven P b d L m)^2 ∧
    r^s * average P b d L (2*m) ≤
      4 * (1 + 6 * Real.exp (-2 * b * s * L)) * (average P b d L m)^2

end Wall

/-- One periodic assignment witnesses the staple and plaquette tests
on homogeneous cubes, and the three fixed-wall replica comparisons. -/
def Claim.homogeneousBoundaryObstruction : Prop :=
  ∃ P : Cube.Pinned, Cube.obstruction P ∧ Cube.plaquetteObstruction P ∧ Wall.obstruction P

end TruthMines.Results.YangMills4DBlockInfluence
