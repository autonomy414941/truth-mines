/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Unique continuation for wave–transport systems with cubic null convexity

In coordinates (r,x,y), write M for the two-by-two symmetric tangential principal
matrix. The hypothesis is strict positivity of M' − d M at scale r³ for a smooth
scalar d. In particular the boundary itself may be totally geodesic with vanishing
first, second and third normal derivatives of M. The lower order control includes
the weight r² on tangential gradients at this threshold. See README for the
connection to compact photon surfaces and a comparison with the literature.
-/

@[expose] public section

noncomputable section
open scoped ContDiff
namespace TruthMines.Results.CubicNullContinuation

abbrev Point := ℝ × ℝ × ℝ

def er : Point := (1,0,0)
def ex : Point := (0,1,0)
def ey : Point := (0,0,1)

/-- Smooth fields on a line times the two-torus, represented on the cover. -/
def fields : Subalgebra ℝ (Point → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ a : Point, a = ex ∨ a = ey → ∀ p, f (p+a) = f p}
  add_mem' := by
    rintro f g ⟨hf, pf⟩ ⟨hg, pg⟩
    exact ⟨hf.add hg, fun a ha p => congrArg₂ (·+·) (pf a ha p) (pg a ha p)⟩
  mul_mem' := by
    rintro f g ⟨hf, pf⟩ ⟨hg, pg⟩
    exact ⟨hf.mul hg, fun a ha p => congrArg₂ (·*·) (pf a ha p) (pg a ha p)⟩
  algebraMap_mem' := by
    intro c
    exact ⟨contDiff_const (c := c), fun a ha p => rfl⟩

abbrev Profile := ↥fields

def radial : Profile := ⟨Prod.fst, contDiff_fst, fun a ha p => by
  rcases ha with rfl | rfl <;> simp [ex, ey]⟩

def diff (v : Point) (u : Profile) : Profile :=
  ⟨fun p => fderiv ℝ (u : Point → ℝ) p v,
    (u.property.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, by
    intro a ha p
    have h : (fun q => u.val (q+a)) = u.val := funext (u.property.2 a ha)
    dsimp only
    rw [← fderiv_comp_add_right, h]⟩

abbrev dr := diff er
abbrev dx := diff ex
abbrev dy := diff ey

/-- The tangential principal coefficients a,b,c, in matrix order a b / b c. -/
structure Matrix2 where
  a : Profile
  b : Profile
  c : Profile

def wave (g : Matrix2) (u : Profile) : Profile :=
  dr (dr u) + dx (g.a * dx u + g.b * dy u) + dy (g.b * dx u + g.c * dy u)

def transport (v w z : Profile) : Profile := dr z + v * dx z + w * dy z

/-- The normal variation on a tangential covector, modulo a multiple of the symbol. -/
def bend (g : Matrix2) (d : Profile) (p : Point) (x y : ℝ) : ℝ :=
  ((dr g.a).val p - d.val p * g.a.val p) * x^2 +
  2 * ((dr g.b).val p - d.val p * g.b.val p) * x*y +
  ((dr g.c).val p - d.val p * g.c.val p) * y^2

def energy (g : Matrix2) (d u : Profile) (p : Point) : ℝ :=
  (u.val p)^2 + (p.1 * (dr u).val p)^2 +
    p.1^3 * bend g d p ((dx u).val p) ((dy u).val p)

/-- Unique continuation through a potentially null-ruled timelike torus.
The wave and transport errors are controlled together by a pointwise inequality.
Multiplication by r⁴ and r⁶ respectively allows singular lower order terms. -/
def Claim.continuation : Prop :=
  ∀ (n l : ℕ) (g : Matrix2) (d v w : Profile)
    (u : Fin n → Profile) (z : Fin l → Profile)
    (R δ C : ℝ), 0 < R → 0 < δ → 0 < C →
    (∀ p : Point, 0 < p.1 → p.1 ≤ R → ∀ x y : ℝ,
      δ * p.1^3 * (x^2+y^2) ≤ bend g d p x y) →
    (∀ p : Point, 0 < p.1 → p.1 ≤ R →
      (∑ i, p.1^4 * ((wave g (u i)).val p)^2) +
        (∑ j, p.1^6 * ((transport v w (z j)).val p)^2) ≤
        C * ((∑ i, energy g d (u i) p) + ∑ j, p.1^4 * ((z j).val p)^2)) →
    (∀ p : Point, p.1 ≤ 0 → (∀ i, (u i).val p = 0) ∧ (∀ j, (z j).val p = 0)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Point, p.1 ≤ ε →
      (∀ i, (u i).val p = 0) ∧ (∀ j, (z j).val p = 0)

end TruthMines.Results.CubicNullContinuation
