module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.ModelInvariance

/-! # Weak BSD and finite Tate–Shafarevich predicates. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- **Weak Birch–Swinnerton-Dyer predicate for `W / F`**:
`W.LSeries` admits a meromorphic continuation `L : ℂ → ℂ` that is holomorphic (`AnalyticAt ℂ L 1`)
at `s = 1` with order of vanishing equal to the Mordell–Weil rank `Module.finrank ℤ W(F)`.
This is the analytic-rank portion of the Core `StrongBSD` convention; it does not assert
entireness or require an explicitly exhibited Mordell–Weil basis. -/
def WeakBSD (F : Type*) [Field F] [NumberField F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  ∃ L : ℂ → ℂ,
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ)

/-- Weak BSD together with finiteness of the actual all-place Tate–Shafarevich group. -/
def WeakBSDAndFiniteSha (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  Finite (pointSha F W) ∧ WeakBSD F W

theorem strongBSD_weakBSD {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (h : StrongBSD F W) :
    WeakBSD F W := by
  rcases h with ⟨_, L, hL, hord, _⟩
  exact ⟨L, hL, hord⟩

theorem strongBSD_weakBSDAndFiniteSha {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (h : StrongBSD F W) :
    WeakBSDAndFiniteSha F W :=
  ⟨h.1, strongBSD_weakBSD h⟩


/-- Weierstrass coordinate-change invariance of `WeakBSD F W`. -/
theorem weakBSD_variableChange_iff (F : Type*) [Field F] [NumberField F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    WeakBSD F (C • W) ↔ WeakBSD F W := by
  unfold WeakBSD
  simp only [hasMeromorphicHasseWeilL_variableChange_iff W C,
    finrank_point_variableChange W C]

/-- Weierstrass coordinate-change invariance of `WeakBSDAndFiniteSha F W`. -/
theorem weakBSDAndFiniteSha_variableChange_iff (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    WeakBSDAndFiniteSha F (C • W) ↔ WeakBSDAndFiniteSha F W := by
  unfold WeakBSDAndFiniteSha
  rw [Equiv.finite_iff (pointShaEquiv_variableChange F W C).toEquiv,
    weakBSD_variableChange_iff F W C]

end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
