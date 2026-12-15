module

public import TruthMines.ZetaMultiplicity.RelativeOrders
public import TruthMines.ZetaMultiplicity.Entire

/-! # Removing the gamma factors and the auxiliary factor -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis NumberField
open Filter Set Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

theorem vanish_centered (s : ℂ) :
    vanish (centeredZeta K) s = vanish poleFactor s + vanish (completedZeta K) s := by
  have hc := (centered_strip K).finite_order s
  have he := (meromorphicOrderAt_congr (centered_eventually K s)).trans
    (meromorphicOrderAt_mul (poleFactor_analytic s).meromorphicAt
      (Z_nf _ _ (mem_univ s)).meromorphicAt)
  have hz : meromorphicOrderAt (completedZeta K) s ≠ ⊤ := by
    intro ht
    apply hc
    rw [he, ht, add_top]
  rw [← WithTop.coe_eq_coe (α := ℤ), WithTop.coe_add, cast_vanish hc,
    cast_vanish (poleFactor_strip.finite_order s), cast_vanish hz, he]

theorem vanish_completed {s : ℂ} (hs : 0 < s.re) :
    vanish (completedZeta K) s = zetaOrder K s := by
  rw [zetaOrder, Hecke.L_empty_order, (Hecke.analyticAt_invArch _ s).meromorphicNFAt
    |>.meromorphicOrderAt_eq_zero_iff.mpr (Hecke.invArch_ne _ hs), zero_add]
  rfl

/-- Order at a nontrivial zero, extended by zero off the open strip. -/
def multiplicity (z : ℂ) : ℤ :=
  if 0 < z.re ∧ z.re < 1 then zetaOrder K z else 0

theorem multiplicity_nonneg (z : ℂ) : 0 ≤ multiplicity K z := by
  unfold multiplicity
  split
  next h =>
    rw [← vanish_completed K h.1]
    exact vanish_nonneg (completed_analytic K
      (by intro he; simp [he] at h) (by intro he; simp [he] at h))
  exact le_rfl

theorem mult_strip {z : ℂ} (h : multiplicity K z ≠ 0) : 0 < z.re ∧ z.re < 1 :=
  by_contra fun hn => h (ite_eq_right hn)

theorem mult_finite (x : ℝ) :
    {z : ℂ | ‖-1 - z‖ ≤ x ∧ multiplicity K z ≠ 0}.Finite := by
  refine (finite_vanish (f := completedZeta K) (fun z _ => (Z_nf _ _ (mem_univ z)).meromorphicAt)
    (isCompact_closedBall (-1 : ℂ) x)).subset ?_
  rintro z ⟨hz, hm⟩
  have hs := mult_strip K hm
  refine ⟨by rwa [Metric.mem_closedBall, dist_eq_norm_sub, norm_sub_rev], ?_⟩
  rw [vanish_completed K hs.1]
  rwa [multiplicity, ite_eq_left hs] at hm

end TruthMines.ZetaMultiplicity
