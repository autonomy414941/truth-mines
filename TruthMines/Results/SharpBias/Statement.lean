module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Statements for the Sharp Bias Bound for Trilinear Forms
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SharpBias

open AlgebraicIndependent Finset Set

def pair {K A I J : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype I] [Fintype J]
    (T : I → J → K) (u : I → A) (y : J → A) : A :=
  ∑ i, ∑ j, T i j • (u i * y j)

def liftTensor {F I J O : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    (T : O → I → J → F) : O → I → J → K :=
  fun o i j => algebraMap F K (T o i j)

/-- Every point on the zero variety of the contraction, over any field
extension, has coordinate transcendence degree at most the ambient
dimension minus `r`. Equivalently, the zero variety has codimension `≥ r`. -/
def GeomAtLeast {F I J O : Type} [Field F] [Fintype I] [Fintype J]
    (T : O → I → J → F) (r : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] (x : I → E) (y : J → E),
    (∀ o, pair (liftTensor E T o) x y = 0) →
      (matroid F E).eRk (range x ∪ range y) + r ≤
        (↑(Fintype.card I + Fintype.card J) : ℕ∞)

/-- Number of rational points on the zero variety of a trilinear tensor. -/
def zeroCount {F I J O : Type} [Field F] [Fintype I] [Fintype J]
    (T : O → I → J → F) : ℕ :=
  Nat.card {p : (I → F) × (J → F) // ∀ o, pair (T o) p.1 p.2 = 0}

def diag (F : Type) [Field F] (r : ℕ) (o i j : Fin r) : F :=
  if i = o then if j = o then 1 else 0 else 0

/-- Probability of the zero contraction on two uniform inputs. -/
def bias {F I J O : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]
    (T : O → I → J → F) : ℝ :=
  (zeroCount T : ℝ) / (Fintype.card F : ℝ) ^ (Fintype.card I + Fintype.card J)

def analyticRank {F I J O : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]
    (T : O → I → J → F) : ℝ :=
  -Real.log (bias T) / Real.log (Fintype.card F)

def factor (F : Type) [Field F] [Fintype F] : ℝ :=
  -Real.log ((2 * Fintype.card F - 1 : ℝ) / (Fintype.card F : ℝ) ^ 2) /
    Real.log (Fintype.card F)

/-- Sharp form of the bias bound, with no division or rounding. -/
def Claim.count_le : Prop :=
  ∀ {F I J O : Type} [Field F] [Fintype F] [Fintype I] [Fintype J] [Fintype O] [DecidableEq I]
    {T : O → I → J → F} {r : ℕ}, GeomAtLeast T r →
      zeroCount T ≤ Fintype.card F ^ (Fintype.card I - r + (Fintype.card J - r)) *
        (2 * Fintype.card F - 1) ^ r

def Claim.bias_le : Prop :=
  ∀ {F I J O : Type} [Field F] [Fintype F] [Fintype I] [Fintype J] [Fintype O] [DecidableEq I]
    {T : O → I → J → F} {r : ℕ}, GeomAtLeast T r →
      bias T ≤ bias (diag F r)

/-- Sharp lower bound on analytic rank at geometric rank at least `r`. -/
def Claim.analyticRank_ge : Prop :=
  ∀ {F I J O : Type} [Field F] [Fintype F] [Fintype I] [Fintype J] [Fintype O] [DecidableEq I]
    {T : O → I → J → F} {r : ℕ}, GeomAtLeast T r →
      factor F * r ≤ analyticRank T

def Claim.diag_rank : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ), GeomAtLeast (diag F r) r

def Claim.diag_count : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (r : ℕ),
    zeroCount (diag F r) = (2 * Fintype.card F - 1) ^ r

def Claim.diag_ar : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (r : ℕ),
    analyticRank (diag F r) = factor F * r

end TruthMines.Results.SharpBias
