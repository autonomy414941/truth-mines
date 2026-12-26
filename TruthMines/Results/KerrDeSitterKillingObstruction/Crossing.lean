module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Factors
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selecting sign-changing equatorial zeros. Only the explicit degree-six
polynomial is analytic. The subsequent deformation can be merely continuous. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

def Changes (f : ℝ → ℝ) (r : ℝ) : Prop :=
  (∃ᶠ t in 𝓝 r, f t < 0) ∧ (∃ᶠ t in 𝓝 r, 0 < f t)

namespace Parameters
variable {b : Parameters} {l u ω : ℝ}

private theorem junction {f : ℝ → ℝ} (c : AnalyticOnNhd ℝ f univ)
    (lt : l < u) (opposite : f l * f u < 0) :
    ∃ r ∈ Ioo l u, f r = 0 ∧ Changes f r := by
  let A := {r | f r < 0}
  let D := {r | 0 < f r}
  have cover : Icc l u ⊆ closure A ∪ closure D := by
    intro x _
    rw [← closure_union,mem_closure_iff_frequently]
    intro hz
    have zero : f =ᶠ[𝓝 x] (fun _ => 0) := hz.mono fun t ht =>
      le_antisymm (not_lt.mp fun p => ht (Or.inr p)) (not_lt.mp fun n => ht (Or.inl n))
    have eq := c.eq_of_eventuallyEq analyticOnNhd_const zero
    rw [eq,zero_mul] at opposite
    exact lt_irrefl _ opposite
  have n : (Icc l u ∩ A).Nonempty ∧ (Icc l u ∩ D).Nonempty := by
    rcases mul_neg_iff.mp opposite with a|a
    · exact ⟨⟨u,right_mem_Icc.mpr lt.le,a.2⟩,⟨l,left_mem_Icc.mpr lt.le,a.1⟩⟩
    · exact ⟨⟨l,left_mem_Icc.mpr lt.le,a.1⟩,⟨u,right_mem_Icc.mpr lt.le,a.2⟩⟩
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (c x (mem_univ _)).continuousAt
  have ca : closure A ⊆ {t | f t ≤ 0} :=
    closure_minimal (fun t h => (show f t < 0 from h).le) (isClosed_le fc continuous_const)
  have cd : closure D ⊆ {t | 0 ≤ f t} :=
    closure_minimal (fun t h => (show 0 < f t from h).le) (isClosed_le continuous_const fc)
  have both : ∃ r ∈ Icc l u, r ∈ closure A ∧ r ∈ closure D := by
    by_contra! hn
    have sub : Icc l u ⊆ (closure A)ᶜ ∪ (closure D)ᶜ := fun _ hx =>
      or_iff_not_imp_left.mpr fun a => hn _ hx (not_not.mp a)
    obtain ⟨d,hd,p⟩ := n.2
    obtain ⟨a,ha,m⟩ := n.1
    obtain ⟨t,ht,q,v⟩ := isPreconnected_Icc _ _ isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl sub ⟨d,hd,fun z => (show 0 < f d from p).not_ge (ca z)⟩
      ⟨a,ha,fun z => (show f a < 0 from m).not_ge (cd z)⟩
    exact (cover ht).elim q v
  obtain ⟨t,ht,a,d⟩ := both
  have z : f t = 0 := le_antisymm (ca a) (cd d)
  have int : t ∈ Ioo l u := by
    constructor
    · exact ht.1.lt_of_ne (fun h => by rw [h,z,zero_mul] at opposite; exact lt_irrefl _ opposite)
    · exact ht.2.lt_of_ne (fun h => by rw [← h,z,mul_zero] at opposite; exact lt_irrefl _ opposite)
  exact ⟨t,int,z,mem_closure_iff_frequently.mp a,mem_closure_iff_frequently.mp d⟩

theorem crossing (lt : l < u) (opp : b.N ω l * b.N ω u < 0) :
    ∃ r ∈ Ioo l u, b.N ω r = 0 ∧ Changes (b.N ω) r := by
  apply junction _ lt opp
  intro x _
  unfold N electric Δ A
  fun_prop

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
