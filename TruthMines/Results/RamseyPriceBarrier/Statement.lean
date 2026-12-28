module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for the local pivot-price barrier on diagonal Ramsey numbers

Defines the price-criterion predicates (`Eligible`, `Offer`, `Cover`, `entropy`, `cap`,
`ExcludesCoin`, `LawTest`, `OneTest`, `SymmetricProfile`, `Plan`, `ProfileCriterion`) and states
`price_barrier` and `profile_barrier`.
-/

@[expose] public section

open Real Set

namespace TruthMines.Results.RamseyPriceBarrier

/-- Neither colour can be disposed of by using a single neighbourhood.
Here x is the fraction of the first forbidden order, and p the density
of the first colour. Both inequalities compare normalized log bounds
after decrementing one of the forbidden orders by t. -/
def Eligible (F : ℝ → ℝ) (x p : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    F x ≤ (1-t) * F ((x-t)/(1-t)) - t * log p ∧
    F x ≤ (1-t) * F (x/(1-t)) - t * log (1-p)

/-- A relaxation of a pivot plan. The row weight is w and the column
weights are u,v. Each column has a linear support for the profile.
The only price test retained is the necessary inequality from assigning
a single random colour with all scores zero. -/
def Offer (F : ℝ → ℝ) (x p : ℝ) : Prop :=
  ∃ w u v a b c d : ℝ, 0 < w ∧ 0 ≤ u ∧ 0 ≤ v ∧
    (∀ y ∈ Icc (0 : ℝ) 1, u * F y ≤ a*y + b*(1-y)) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, v * F y ≤ d*y + c*(1-y)) ∧
    exp (-(a+u*log p)/w) + exp (-(c+v*log (1-p))/w) ≤ 1 ∧
    x*(a+d) + (1-x)*(b+c) < (w+u+v)*F x

/-- Allow arbitrary continuous profiles and real plans that can vary
with both parameters. The boundary requirement is weaker than binary
entropy near the endpoints. -/
def Cover (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 1) ∧
  (∀ x ∈ Icc (0 : ℝ) (1/100), (9/2)*x ≤ F x ∧ (9/2)*x ≤ F (1-x)) ∧
  ∀ x ∈ Ioo (1/100 : ℝ) (99/100), ∀ p ∈ Ioo (0 : ℝ) 1, Eligible F x p → Offer F x p

noncomputable def entropy (q : ℝ) : ℝ := -q*log q - (1-q)*log (1-q)

/-- The probability cap at a column of weight μ, price a and degree d. -/
noncomputable def cap (w μ a d : ℝ) : ℝ := exp (-(a+μ*log d)/w)

/-- The regular and jump scores can all be zero, with the colour a
single coin. This predicate asks for exclusion even on just the
interior of the two cap constraints. -/
def ExcludesCoin (D E : ℝ) : Prop :=
  ¬ ∃ t ∈ Icc (0 : ℝ) 1, t < D ∧ 1-t < E

/-- Permit arbitrary cap overestimates D,E and any calibration between
the fitting thresholds and the two actual degrees. No upper comparison
with the actual degree is required for a dummy column. -/
def LawTest (w u a c p q d : ℝ) : Prop :=
  ∃ r s D E : ℝ, p ≤ r ∧ r ≤ d ∧ q ≤ s ∧ (0 < u → s ≤ 1-d) ∧
    cap w 1 a r ≤ D ∧ cap w u c s ≤ E ∧ ExcludesCoin D E

/-- The one-column formulas (allowing price inflation). The lower
estimate U on the expectation of the minimum must hold at the
identically zero regular entry. This gives both upper bounds on U.
The term J - wΔ in the blue price is (1-α) J + α K. -/
def OneTest (w a c p : ℝ) : Prop :=
  ∃ ξ U ζ J K : ℝ, ξ ∈ Ioo (0 : ℝ) 1 ∧ 0 < U ∧ U ≤ 1 ∧ U ≤ exp ζ ∧
    0 ≤ J ∧ 0 ≤ K ∧ -log p - w*log ((1-ξ)*U) ≤ a ∧
    (1-0.85*(1-ξ))*J + 0.85*(1-ξ)*K + w*ζ - w*log (ξ*U) ≤ c

def SymmetricProfile (F : ℝ → ℝ) : Prop := ∀ y ∈ Icc (0 : ℝ) 1, F (1-y) = F y

/-- Fitting thresholds, two supporting lines, strict budget and
either the neutral-law test or the one-column formulas. -/
def Plan (F : ℝ → ℝ) (l d : ℝ) : Prop :=
  ∃ w u p q a b c e : ℝ, 0 < w ∧ 0 ≤ u ∧ p ∈ Ioo (0 : ℝ) 1 ∧ q ∈ Ioo (0 : ℝ) 1 ∧
    p < d ∧ (0 < u → q < 1-d) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, F y ≤ a*y + b*(1-y)) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, u*F y ≤ c*y + e*(1-y)) ∧
    (1-l)*(a+e)+l*(b+c) < (1+w+u)*F l ∧
    (LawTest w u a c p q d ∨ (u = 0 ∧ OneTest w a c p))

/-- The gate uses a slope m no larger than the left derivative M.
Thus taking the smaller of the two slopes at a knot is allowed.
No mesh size is specified. -/
def ProfileCriterion (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 1) ∧ SymmetricProfile F ∧
  (∀ x ∈ Icc (0 : ℝ) (1/100), entropy x ≤ F x) ∧
  ∀ x ∈ Ioc (1/100 : ℝ) (1/2), ∃ m M δ : ℝ, m ≤ M ∧ 0 < δ ∧
    (∀ y ∈ Icc (x-δ) x, F y = F x + (y-x)*M) ∧
    ∀ d ∈ Ioo (0 : ℝ) 1, 1-exp (-(F x+(1-x)*m)) ≤ d → Plan F x d ∨ Plan F (1-x) (1-d)

/-- No cover with these local prices gives an exponential base below 2.692. -/
def Claim.price_barrier : Prop :=
  ∀ {F : ℝ → ℝ}, Cover F → 2692/1000 < exp (2 * F (1/2))

/-- Specialization to the symmetric profile criterion with normalized
plans, reversible colour order, and the stated price tests. -/
def Claim.profile_barrier : Prop :=
  ∀ {F : ℝ → ℝ}, ProfileCriterion F → 2692/1000 < exp (2 * F (1/2))

end TruthMines.Results.RamseyPriceBarrier
