module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-!
# Center sheets in the genuine periodic SU(2) Wilson integral

The signs on the four boundary links multiply to the sign change of each plaquette,
including repeated sides on short tori. The same change of variables preserves
product Haar, not necessarily the Wilson Gibbs measure. Consequently a twisted
partition function depends only on the sheet modulo such coboundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open _root_.MeasureTheory
open scoped Matrix

variable {L : Fin 4 → ℕ}

/-- The two elements of the center used for the Wilson twist. -/
def signElement (b : Bool) : SUN 2 := if b then su2NegOne else 1

/-- Multiply a group element by the indicated central sign. -/
def flip (b : Bool) (g : SUN 2) : SUN 2 := signElement b * g

@[simp] theorem flip_false (g : SUN 2) : flip false g = g := by
  simp [flip, signElement]

@[simp] theorem flip_true_val (g : SUN 2) : (flip true g).1 = -g.1 := by
  change -(1 : Matrix (Fin 2) (Fin 2) ℂ) * g.1 = -g.1
  simp

theorem flip_mul (a b : Bool) (g h : SUN 2) :
    flip a g * flip b h = flip (a ^^ b) (g * h) := by
  apply Subtype.ext
  cases a <;> cases b <;> simp [Submonoid.coe_mul]

theorem flip_inv (b : Bool) (g : SUN 2) : (flip b g)⁻¹ = flip b g⁻¹ := by
  cases b with
  | false => simp
  | true =>
    apply Subtype.ext
    rw [flip_true_val]
    change (flip true g).1ᴴ = -g.1ᴴ
    rw [flip_true_val, Matrix.conjTranspose_neg]

theorem flip_flip (a b : Bool) (g : SUN 2) : flip a (flip b g) = flip (a ^^ b) g := by
  cases a <;> cases b <;> apply Subtype.ext <;> simp

/-- A multiplicative change of coordinates on the link variables. -/
def flipConfig (s : Link4D L → Bool) (U : GaugeConfig 2 L) : GaugeConfig 2 L :=
  fun e => flip (s e) (U e)

/-- The mod-two incidence of the changed links with an actual oriented plaquette. -/
def boundarySign (s : Link4D L → Bool) (p : Plaquette4D L) : Bool :=
  ((s (p.1.1, p.1.2.1) ^^ s (shiftSite p.1.1 p.1.2.1, p.1.2.2)) ^^
    s (shiftSite p.1.1 p.1.2.2, p.1.2.1)) ^^ s (p.1.1, p.1.2.2)

private theorem xorInterleave (a b c d e f g h : Bool) :
    ((((a ^^ b) ^^ (c ^^ d)) ^^ (e ^^ f)) ^^ (g ^^ h)) =
      ((((a ^^ c) ^^ e) ^^ g) ^^ (((b ^^ d) ^^ f) ^^ h)) := by decide +revert

/-- The plaquette boundary incidence is additive in the mod-two link signs. -/
theorem boundary_xor (s t : Link4D L → Bool) (p : Plaquette4D L) :
    boundarySign (fun e => s e ^^ t e) p = (boundarySign s p ^^ boundarySign t p) := by
  exact xorInterleave _ _ _ _ _ _ _ _

theorem plaquetteHolonomy_flipConfig (s : Link4D L → Bool) (U : GaugeConfig 2 L)
    (p : Plaquette4D L) :
    plaquetteHolonomy (flipConfig s U) p = flip (boundarySign s p) (plaquetteHolonomy U p) := by
  simp only [plaquetteHolonomy, flipConfig, flip_inv, flip_mul, boundarySign]

variable [∀ μ, NeZero (L μ)]

/-- Finite-volume Boltzmann factor with sign-reversed character on the specified plaquettes. -/
noncomputable def twistedWeight (β : ℝ) (t : Plaquette4D L → Bool) (U : GaugeConfig 2 L) : ℝ :=
  Real.exp (-(β * ∑ p : Plaquette4D L, (1 - (flip (t p) (plaquetteHolonomy U p)).1.trace.re / 2)))

@[simp] theorem twistedWeight_false (β : ℝ) (U : GaugeConfig 2 L) :
    twistedWeight β (fun _ => false) U = boltzmannWeight β U := by
  simp [twistedWeight, boltzmannWeight, wilsonAction]

theorem continuous_twistedWeight (β : ℝ) (t : Plaquette4D L → Bool) :
    Continuous (twistedWeight β t) := by
  apply Real.continuous_exp.comp
  apply Continuous.neg
  apply continuous_const.mul
  refine continuous_finsetSum _ fun p _ => continuous_const.sub (Continuous.div_const ?_ _)
  apply Complex.continuous_re.comp
  apply Continuous.matrix_trace
  exact (continuous_const.mul (continuous_plaquetteHolonomy p)).subtype_val

theorem twistedWeight_flipConfig (β : ℝ) (t : Plaquette4D L → Bool) (s : Link4D L → Bool)
    (U : GaugeConfig 2 L) :
    twistedWeight β t (flipConfig s U) = twistedWeight β (fun p => t p ^^ boundarySign s p) U := by
  simp only [twistedWeight, plaquetteHolonomy_flipConfig, flip_flip]

/-- Finite-volume partition function with a prescribed center twist. -/
noncomputable def twistedPartition (β : ℝ) (t : Plaquette4D L → Bool) : ℝ :=
  ∫ U, twistedWeight β t U ∂configHaar 2 L

@[simp] theorem twistedPartition_false (β : ℝ) :
    twistedPartition (L := L) β (fun _ => false) = partitionFunction 2 L β := by
  simp [twistedPartition, partitionFunction]

/-- A change of representative of the dual center sheet leaves its partition function unchanged. -/
theorem twistedPartition_coboundary (β : ℝ) (t : Plaquette4D L → Bool) (s : Link4D L → Bool) :
    twistedPartition β (fun p => t p ^^ boundarySign s p) = twistedPartition β t := by
  let c : GaugeConfig 2 L := fun e => signElement (s e)
  change (∫ U, twistedWeight β (fun p => t p ^^ boundarySign s p) U ∂configHaar 2 L) = _
  simp_rw [← twistedWeight_flipConfig β t s]
  exact integral_mul_left_eq_self (twistedWeight β t) c

/-- Density insertion representing the signed sheet relative to the ordinary Wilson measure. -/
noncomputable def insertion (β : ℝ) (t : Plaquette4D L → Bool) (U : GaugeConfig 2 L) : ℝ :=
  twistedWeight β t U / boltzmannWeight β U

theorem continuous_insertion (β : ℝ) (t : Plaquette4D L → Bool) :
    Continuous (insertion β t) :=
  (continuous_twistedWeight β t).div (continuous_boltzmannWeight β)
    (fun U => (boltzmannWeight_pos β U).ne')

theorem expectation_insertion (β : ℝ) (t : Plaquette4D L → Bool) :
    wilsonExpectation 2 L β (insertion β t) = twistedPartition β t / partitionFunction 2 L β := by
  unfold wilsonExpectation twistedPartition insertion
  simp_rw [div_mul_cancel₀ _ (boltzmannWeight_pos β _).ne']

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
