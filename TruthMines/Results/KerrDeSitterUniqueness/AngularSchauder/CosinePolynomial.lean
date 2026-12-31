/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularOperator
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialCosine
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialLiftHolder
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The genuine cosine-polynomial class of zonal functions

The class consists of the finite linear span of the actual monomials
in the two cosines. It populates the analytic radial estimates and is
preserved by the weighted angular differential operator.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ

/-- Actual monomial in the cosine coordinates. -/
def cosineMonomial (a b : ℕ) (z : Plane) : ℝ := Real.cos z.1^a * Real.cos z.2^b

/-- Genuine finite cosine-polynomial span. -/
def cosinePolynomialSpace : Submodule ℝ (Plane → ℝ) :=
  Submodule.span ℝ (Set.range (fun p : ℕ × ℕ => cosineMonomial p.1 p.2))

/-- The membership condition does not impose a fixed degree. -/
def IsCosinePolynomial (f : Plane → ℝ) : Prop := f ∈ cosinePolynomialSpace

theorem cosineMonomial_mem (a b : ℕ) : IsCosinePolynomial (cosineMonomial a b) :=
  Submodule.subset_span ⟨(a,b),rfl⟩

theorem IsCosinePolynomial.induction {p : (Plane → ℝ) → Prop} {f : Plane → ℝ}
    (hf : IsCosinePolynomial f) (hmon : ∀ a b, p (cosineMonomial a b))
    (hzero : p 0) (hadd : ∀ f g, p f → p g → p (f+g))
    (hsmul : ∀ c : ℝ, ∀ f, p f → p (c • f)) : p f := by
  exact Submodule.span_induction (p := fun x _ => p x) (fun x hx => by
    obtain ⟨⟨a,b⟩,rfl⟩ := hx
    exact hmon a b) hzero (fun f g _ _ hf hg => hadd f g hf hg)
    (fun c f _ hf => hsmul c f hf) hf

theorem IsCosinePolynomial.contDiff {f : Plane → ℝ} (hf : IsCosinePolynomial f) :
    ContDiff ℝ ω f := by
  apply hf.induction
  · intro a b
    exact (Real.contDiff_cos.comp contDiff_fst).pow a |>.mul ((Real.contDiff_cos.comp contDiff_snd).pow b)
  · exact contDiff_const
  · intro f g hf hg
    exact hf.add hg
  · intro c f hf
    exact hf.const_smul c

theorem IsCosinePolynomial.period_even {f : Plane → ℝ} (hf : IsCosinePolynomial f) :
    (∀ x y, f (x+2*Real.pi,y) = f (x,y)) ∧
    (∀ x y, f (x,y+2*Real.pi) = f (x,y)) ∧
    (∀ x y, f (-x,y) = f (x,y)) ∧
    (∀ x y, f (x,-y) = f (x,y)) := by
  apply hf.induction
  · intro a b
    simp [cosineMonomial,Real.cos_add_two_pi,Real.cos_neg]
  · simp
  · intro f g hf hg
    exact ⟨fun x y => by simp [hf.1,hg.1],
      fun x y => by simp [hf.2.1,hg.2.1],
      fun x y => by simp [hf.2.2.1,hg.2.2.1],
      fun x y => by simp [hf.2.2.2,hg.2.2.2]⟩
  · intro c f hf
    exact ⟨fun x y => by simp [hf.1],fun x y => by simp [hf.2.1],
      fun x y => by simp [hf.2.2.1],fun x y => by simp [hf.2.2.2]⟩

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The true double radial lift. This is not merely a function on the
open polar cell. -/
def doubleRadial (f : Plane → ℝ) (z : X × Y) : ℝ := f (‖z.1‖,‖z.2‖)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- Cosine polynomials really lift analytically through both axes. -/
theorem IsCosinePolynomial.doubleRadial_contDiff {f : Plane → ℝ} (hf : IsCosinePolynomial f) :
    ContDiff ℝ ω (doubleRadial f : X × Y → ℝ) := by
  apply hf.induction
  · intro a b
    exact (contDiff_cos_norm.comp contDiff_fst).pow a |>.mul ((contDiff_cos_norm.comp contDiff_snd).pow b)
  · exact contDiff_const
  · intro f g hf hg
    exact hf.add hg
  · intro c f hf
    exact hf.const_smul c

omit [FiniteDimensional ℝ Y] in
/-- The first radialized factor retains its separate evenness and
analyticity in the other distinguished real coordinate. -/
theorem IsCosinePolynomial.singleRadial_contDiff {f : Plane → ℝ} (hf : IsCosinePolynomial f) :
    ContDiff ℝ ω (fun z : ℝ × Y => f (z.1,‖z.2‖)) := by
  apply hf.induction
  · intro a b
    exact (Real.contDiff_cos.comp contDiff_fst).pow a |>.mul ((contDiff_cos_norm.comp contDiff_snd).pow b)
  · exact contDiff_const
  · intro f g hf hg
    exact hf.add hg
  · intro c f hf
    exact hf.const_smul c

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
