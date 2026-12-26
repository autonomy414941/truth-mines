module
public import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Linarith

/-! Recover a single support from finite balanced inequalities by applying the
M. Riesz extension theorem to the cone of finite epigraph sums. This avoids any
closedness hypothesis on the set of allowable minors. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem scale_cost (C : Set V) (h : V → ℝ) (hh : ∀ x ∈ C, ∀ t : ℝ, 0 < t →
    h (t • x) = t * h x) (t : ℝ) (ht : 0 < t) (l : List V) (hl : ∀ x ∈ l, x ∈ C) :
    ((l.map (t • ·)).map h).sum = t * (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hh x (hl x List.mem_cons_self) t ht
    have hxs : ∀ y ∈ xs, y ∈ C := fun y hy => hl _ (List.mem_cons_of_mem _ hy)
    simp [hx, ih hxs, mul_add]

private def costCone (C : Set V) (h : V → ℝ)
    (hC : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C)
    (hh : ∀ x ∈ C, ∀ t : ℝ, 0 < t → h (t • x) = t * h x) :
    PointedCone ℝ (V × ℝ) where
  carrier := {z | ∃ l : List V, (∀ x ∈ l, x ∈ C) ∧ l.sum = z.1 ∧ (l.map h).sum ≤ z.2}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro ⟨u,r⟩ ⟨v,s⟩ ⟨l,hl,hu,hr⟩ ⟨m,hm,hv,hs⟩
    refine ⟨l ++ m, ?_, ?_, ?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (hl x) (hm x)
    · simpa using congrArg₂ (· + ·) hu hv
    · simpa using add_le_add hr hs
  smul_mem' := by
    rintro ⟨t,ht⟩ ⟨v,r⟩ ⟨l,hl,hv,hr⟩
    rcases eq_or_lt_of_le' ht with ht₀ | ht₀
    · subst t
      exact ⟨[], by simp⟩
    · refine ⟨l.map (t • ·), ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hC _ (hl _ hy) _ ht₀
      · rw [← List.smul_sum, hv]
        rfl
      · rw [scale_cost C h hh t ht₀ l hl]
        exact mul_le_mul_of_nonneg_left hr ht

/-- Every balanced sum is nonnegative exactly as required by a linear
minorant. The hypothesis `cover` concerns positive sums in C, not limits of
such sums. -/
theorem support_of_balanced_cost (C : Set V) (h : V → ℝ)
    (hC : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C)
    (hh : ∀ x ∈ C, ∀ t : ℝ, 0 < t → h (t • x) = t * h x)
    (balance : ∀ l : List V, (∀ x ∈ l, x ∈ C) → l.sum = 0 → 0 ≤ (l.map h).sum)
    (cover : ∀ x : V, ∃ l : List V, (∀ y ∈ l, y ∈ C) ∧ l.sum = x) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ x ∈ C, L x ≤ h x := by
  let E := costCone C h hC hh
  let f : (V × ℝ) →ₗ.[ℝ] ℝ := ((0 : V →ₗ[ℝ] ℝ).toPMap ⊥).coprod
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤)
  have hz : ∀ x : f.domain, (x : V × ℝ) ∈ E → 0 ≤ f x := by
    rintro ⟨⟨u,r⟩,hu⟩ ⟨l,hl,heq,hle⟩
    have hu₀ : u = 0 := hu.1
    change 0 ≤ 0 + r
    simpa using (balance l hl (heq.trans hu₀)).trans hle
  have hd : ∀ y : V × ℝ, ∃ x : f.domain, (x : V × ℝ) + y ∈ E := by
    rintro ⟨v,r⟩
    obtain ⟨l,hl,hv⟩ := cover v
    refine ⟨⟨(0,(l.map h).sum-r), ⟨Submodule.zero_mem _,trivial⟩⟩, l, hl, ?_, ?_⟩
    · simpa using hv
    · change (l.map h).sum ≤ (l.map h).sum - r + r
      linarith
  obtain ⟨g, hg, hg₀⟩ := riesz_extension E f hz hd
  have gvertical (r : ℝ) : g (0,r) = r := by
    simpa [f] using hg ⟨(0,r),⟨Submodule.zero_mem _,trivial⟩⟩
  refine ⟨-g.comp (LinearMap.inl ℝ V ℝ), fun x hx => ?_⟩
  have hpoint : (x,h x) ∈ E := ⟨[x], by simpa using hx, by simp, by simp⟩
  have hpos := hg₀ (x,h x) hpoint
  have hsum : (x,h x) = (x,0) + (0,h x) := by simp
  rw [hsum, map_add, gvertical] at hpos
  change -(g (x,0)) ≤ h x
  linarith

end TruthMines.Results.MorreyFlatRowSupport
end
