module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.Observable
public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.FundamentalAdjoint
public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.HalfComparison
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Mack–Petkova type Wilson-loop comparison

An oriented link word is a word in the free group on the actual positive
lattice links; inverse letters traverse the oppositely oriented link.
Every Wilson contour is such a word. Its normalized trace transforms
by exactly the corresponding sign character of the Z2 link variables.
Apply the genuine Haar comparison for center-covariant observables, with
the standard Wilson measure or with its fundamental-adjoint extension.

See G. Mack, comparison inequalities (5.1)–(5.8), DESY 80-003 (1980),
for the standard SU(2) extension of the Mack–Petkova comparison.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open Ginibre SU2WilsonBessel

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Evaluation of the center-link configuration at an actual positive link. -/
def centerEval (e : Link4D L) : CenterConfig L →* Multiplicative Bool where
  toFun s := Multiplicative.ofAdd (s.toAdd e)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The center parallel transporter along any lattice link word. -/
def wordSign (w : FreeGroup (Link4D L)) : CenterConfig L →* Multiplicative Bool :=
  FreeGroup.lift centerEval w

/-- The genuine Z2 Wilson character of a link word. -/
def wordCharacter (w : FreeGroup (Link4D L)) : CenterConfig L →* ℝ where
  toFun s := sign (wordSign w s).toAdd
  map_one' := by rw [map_one]; rfl
  map_mul' s t := by rw [map_mul]; exact sign_xor (wordSign w s).toAdd (wordSign w t).toAdd

omit [∀ μ, NeZero (L μ)] in
theorem wordCharacter_sign (w : FreeGroup (Link4D L)) (s : CenterConfig L) :
    wordCharacter w s = 1 ∨ wordCharacter w s = -1 := by
  change sign (wordSign w s).toAdd = 1 ∨ sign (wordSign w s).toAdd = -1
  cases (wordSign w s).toAdd <;> simp

omit [∀ μ, NeZero (L μ)] in
@[simp] private theorem wordSign_one (s : CenterConfig L) :
    (wordSign 1 s).toAdd = false := by
  simp [wordSign]
  rfl

omit [∀ μ, NeZero (L μ)] in
@[simp] private theorem wordSign_of (e : Link4D L) (s : CenterConfig L) :
    (wordSign (FreeGroup.of e) s).toAdd = s.toAdd e := by
  simp [wordSign,centerEval]

omit [∀ μ, NeZero (L μ)] in
@[simp] private theorem wordSign_inv (w : FreeGroup (Link4D L)) (s : CenterConfig L) :
    (wordSign w⁻¹ s).toAdd = (wordSign w s).toAdd := by
  simp only [wordSign,map_inv,MonoidHom.inv_apply]
  rfl

omit [∀ μ, NeZero (L μ)] in
@[simp] private theorem wordSign_mul (v w : FreeGroup (Link4D L)) (s : CenterConfig L) :
    (wordSign (v*w) s).toAdd = ((wordSign v s).toAdd ^^ (wordSign w s).toAdd) := by
  simp only [wordSign,map_mul,MonoidHom.mul_apply]
  rfl

/-- The ordinary parallel transporter of a word in the original gauge links,
with no change to the configuration space or link measure. -/
def wordHolonomy (w : FreeGroup (Link4D L)) (U : GaugeConfig 2 L) : SUN 2 :=
  FreeGroup.lift U w

omit [∀ μ, NeZero (L μ)] in
theorem continuous_wordHolonomy (w : FreeGroup (Link4D L)) :
    Continuous (wordHolonomy w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    rw [show wordHolonomy (L := L) 1 = fun _ => 1 from funext fun U => map_one (FreeGroup.lift U)]
    exact continuous_const
  | of e =>
    rw [show wordHolonomy (FreeGroup.of e) = fun U => U e from funext fun U => FreeGroup.lift_apply_of]
    exact continuous_apply e
  | inv_of e ih =>
    rw [show wordHolonomy (FreeGroup.of e)⁻¹ = fun U => (wordHolonomy (FreeGroup.of e) U)⁻¹ from
      funext fun U => map_inv (FreeGroup.lift U) (FreeGroup.of e)]
    exact ih.inv
  | mul v w hv hw =>
    rw [show wordHolonomy (v*w) = fun U => wordHolonomy v U * wordHolonomy w U from
      funext fun U => map_mul (FreeGroup.lift U) v w]
    exact hv.mul hw

omit [∀ μ, NeZero (L μ)] in
theorem wordHolonomy_flipConfig (w : FreeGroup (Link4D L)) (s : CenterConfig L)
    (U : GaugeConfig 2 L) :
    wordHolonomy w (flipConfig s.toAdd U) =
      flip (wordSign w s).toAdd (wordHolonomy w U) := by
  induction w using FreeGroup.induction_on with
  | one => simp [wordHolonomy]
  | of e => simp [wordHolonomy,flipConfig]
  | inv_of e ih =>
    change (FreeGroup.lift (flipConfig s.toAdd U)) ((FreeGroup.of e)⁻¹) =
      flip (wordSign ((FreeGroup.of e)⁻¹) s).toAdd ((FreeGroup.lift U) ((FreeGroup.of e)⁻¹))
    rw [map_inv,map_inv,wordSign_inv,← flip_inv]
    exact congrArg Inv.inv ih
  | mul a b ha hb =>
    change FreeGroup.lift (flipConfig s.toAdd U) (a*b) =
      flip (wordSign (a*b) s).toAdd (FreeGroup.lift U (a*b))
    rw [map_mul,map_mul,wordSign_mul,← flip_mul]
    exact congrArg₂ (· * ·) ha hb

/-- The normalized fundamental Wilson trace, in particular for every
closed oriented contour in the given lattice. -/
noncomputable def wordTrace (w : FreeGroup (Link4D L)) (U : GaugeConfig 2 L) : ℝ :=
  halfTrace (wordHolonomy w U)

omit [∀ μ, NeZero (L μ)] in
theorem continuous_wordTrace (w : FreeGroup (Link4D L)) :
    Continuous (wordTrace w) := continuous_halfTrace.comp (continuous_wordHolonomy w)

omit [∀ μ, NeZero (L μ)] in
theorem abs_wordTrace_le_one (w : FreeGroup (Link4D L)) (U : GaugeConfig 2 L) :
    |wordTrace w U| ≤ 1 := by
  unfold wordTrace halfTrace
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  simpa using abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp (wordHolonomy w U).2).1)

omit [∀ μ, NeZero (L μ)] in
theorem wordTrace_flipConfig (w : FreeGroup (Link4D L)) (s : CenterConfig L) (U : GaugeConfig 2 L) :
    wordTrace w (flipConfig s.toAdd U) = wordCharacter w s * wordTrace w U := by
  rw [wordTrace,wordHolonomy_flipConfig,halfTrace_flip]
  rfl

/-- The true normalized Z2 gauge expectation of the same oriented link word. -/
noncomputable def centerWordExpectation (β : ℝ) (w : FreeGroup (Link4D L)) : ℝ :=
  Ginibre.numerator faceCharacter (wordCharacter w) (fun _ => β) /
    Ginibre.partition (faceCharacter (L := L)) (fun _ => β)

/-- Mack–Petkova type Wilson-loop comparison for the genuine standard SU(2)
model and all its fundamental-adjoint variants: every normalized link-word
expectation in absolute value is bounded by the corresponding Z2 loop at
the absolute fundamental coupling. No restriction on the contour length,
self-intersections, winding, or the sign of the adjoint coupling. -/
theorem fundamentalAdjointWord_ginibre (βF βA : ℝ) (w : FreeGroup (Link4D L)) :
    |weightedNumerator βF (adjointDensity βA) (wordTrace w) /
      fundamentalAdjointPartition (L := L) βF βA (fun _ => false)| ≤
      centerWordExpectation |βF| w :=
  weightedObservable_ginibre βF _ _ (continuous_adjointDensity βA)
    (fun _ => Real.exp_pos _) (continuous_wordTrace w) (abs_wordTrace_le_one w)
    (wordCharacter w) (wordCharacter_sign w) (adjointDensity_flipConfig βA) (wordTrace_flipConfig w)

/-- The direct classical Wilson-loop comparison in the preexisting pure
Wilson expectation itself. -/
theorem wilsonWord_ginibre (β : ℝ) (w : FreeGroup (Link4D L)) :
    |wilsonExpectation 2 L β (wordTrace w)| ≤ centerWordExpectation |β| w := by
  have h := weightedObservable_ginibre β (fun _ => 1) (wordTrace w) continuous_const
    (fun _ => zero_lt_one) (continuous_wordTrace w) (abs_wordTrace_le_one w)
    (wordCharacter w) (wordCharacter_sign w) (fun _ _ => rfl) (wordTrace_flipConfig w)
  simpa [weightedNumerator,wilsonExpectation,centerWordExpectation] using h

/-- The straight path word along the existing periodic positive-link path. -/
def straightWord (μ : Fin 4) : ℕ → Site4D L → FreeGroup (Link4D L)
  | 0, _ => 1
  | n+1, x => FreeGroup.of (x,μ) * straightWord μ n (shiftSite x μ)

omit [∀ μ, NeZero (L μ)] in
@[simp] theorem lift_straightWord (U : GaugeConfig 2 L) (μ : Fin 4) (n : ℕ) (x : Site4D L) :
    FreeGroup.lift U (straightWord μ n x) = straightHolonomy U μ n x := by
  induction n generalizing x with
  | zero => simp [straightWord,straightHolonomy]
  | succ n ih => simp [straightWord,straightHolonomy,ih]

/-- The ordered boundary word of the repository's actual Wilson rectangle. -/
def rectangleWord (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) : FreeGroup (Link4D L) :=
  straightWord μ a x * straightWord ν b (shiftSiteN x μ a) *
    (straightWord μ a (shiftSiteN x ν b))⁻¹ * (straightWord ν b x)⁻¹

omit [∀ μ, NeZero (L μ)] in
theorem wordHolonomy_rectangleWord (U : GaugeConfig 2 L) (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    wordHolonomy (rectangleWord x μ ν a b) U = rectangleHolonomy U x μ ν a b := by
  simp [wordHolonomy,rectangleWord,rectangleHolonomy]

/-- The established rectangular Wilson observable inherits the all-coupling
comparison directly, without requiring any half-period restriction. -/
theorem rectangleMean_ginibre (β : ℝ) (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    |StaticCharge.rectangleMean β x μ ν a b| ≤ centerWordExpectation |β| (rectangleWord x μ ν a b) := by
  have h := wilsonWord_ginibre β (rectangleWord x μ ν a b)
  have e : wordTrace (rectangleWord x μ ν a b) = fun U => halfTrace (rectangleHolonomy U x μ ν a b) := by
    funext U
    rw [wordTrace,wordHolonomy_rectangleWord]
  rw [StaticCharge.rectangleMean, ← e]
  exact h

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
