module

public import TruthMines.Results.StrongCancellation.Marginals

/-!
# A projection with one possible collision

For a fixed member x of a strongly cancellative set, a projection
is injective on the other members. Including x costs at most
2 ln(2) divided by the set size in entropy. At most one of the
two projections can suffer this loss for a given x.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

variable {Ω Γ : Type} {x : Ω} {f : Ω → Γ}

def Away (f : Ω → Γ) (x : Ω) : Prop :=
  ∀ y z, y ≠ x → z ≠ x → f y = f z → y = z

theorem Away.injective (h : Away f x) (hu : ∀ y, y ≠ x → f y ≠ f x) :
    Function.Injective f := by
  intro y z he
  by_cases hy : y = x
  · subst y
    exact (by_contra fun hz ↦ hu z (Ne.symm hz) he.symm)
  by_cases hz : z = x
  · subst z
    exact False.elim (hu y hy he)
  exact h y z hy hz he

variable [Fintype Ω] [Nonempty Ω]

private theorem pair (h : Away f x) {y : Ω} (hy : y ≠ x) (he : f y = f x) :
    (Law.uniform Ω).cell f (f x) = 2 * (Fintype.card Ω : ℝ)⁻¹ := by
  have hh : univ.filter (fun z ↦ f z = f x) = ({x,y} : Finset Ω) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hz
      exact or_iff_not_imp_left.mpr (fun hn ↦ h z y hn hy (hz.trans he.symm))
    rintro (rfl|rfl)
    · rfl
    exact he
  rw [Law.cell,hh,sum_pair hy.symm]
  simp [Law.uniform,two_mul]

private theorem isolated (h : Away f x) {z : Ω} (hz : z ≠ x) (hf : f z ≠ f x) :
    (Law.uniform Ω).cell f (f z) = (Fintype.card Ω : ℝ)⁻¹ := by
  have hh : univ.filter (fun u ↦ f u = f z) = ({z} : Finset Ω) := by
    ext u
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro he
      exact h u z (fun hu ↦ hf (he.symm.trans (congrArg f hu))) hz he
    exact fun hu ↦ congrArg f hu
  rw [Law.cell,hh,sum_singleton]
  rfl

theorem Away.lower (h : Away f x) :
    log (Fintype.card Ω) - 2*log 2 / Fintype.card Ω ≤ (Law.uniform Ω).info f := by
  by_cases hu : ∀ y, y ≠ x → f y ≠ f x
  · rw [Law.info_injective _ _ (h.injective hu),Law.entropy_uniform]
    exact sub_le_self _ (by have := log_nonneg (by norm_num : (1:ℝ) ≤ 2); positivity)
  push Not at hu
  obtain ⟨y,hy,he⟩ := hu
  let P := Law.uniform Ω
  let w := (Fintype.card Ω : ℝ)⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hx : P.cell f (f x) = 2*w := pair h hy he
  have hh (z : Ω) : P.w z * -log (P.cell f (f z)) =
      P.w z * -log (P.w z) - (if z = x then w*log 2 else 0)
        - (if z = y then w*log 2 else 0) := by
    change w * -log _ = w * -log w - _ - _
    by_cases hz : z = x
    · subst z
      rw [hx,log_mul (by norm_num) hw.ne',ite_eq_left rfl,ite_eq_right hy.symm]
      ring
    by_cases hz' : z = y
    · subst z
      rw [he,hx,log_mul (by norm_num) hw.ne',ite_eq_right hy,ite_eq_left rfl]
      ring
    have hu : f z ≠ f x := fun ha ↦ hz' (h z y hz hy (ha.trans he.symm))
    rw [show P.cell f (f z) = w from isolated h hz hu,ite_eq_right hz,ite_eq_right hz']
    ring
  have hs := sum_congr (s₁ := univ) rfl (fun z _ ↦ hh z)
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)] at hs
  change P.info f = P.entropy - w*log 2 - w*log 2 at hs
  unfold P w at hs
  rw [Law.entropy_uniform] at hs
  rw [hs,div_eq_mul_inv]
  exact le_of_eq (by ring)


end TruthMines.Results.StrongCancellation
