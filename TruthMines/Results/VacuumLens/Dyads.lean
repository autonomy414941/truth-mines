module

public import TruthMines.Results.VacuumLens.Leading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factoring the simple and confluent principal parts
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology
open scoped Matrix

abbrev Column := Fin 3 → ℝ

variable {F : ℝ → Mat} {s : Finset ℝ} {a h : ℝ} {D R : Mat}

private theorem unit_factor (hs : ∀ i j, D i j = D j i) (ht : 0 < D.trace)
    (hp : ∀ i j k, pivot i j k D = 0) :
    ∃ (u : Column) (k : Fin 3), u k ≠ 0 ∧ ∀ i j, D i j = u i*u j := by
  have he : ∃ k, 0 < D k k := by
    by_contra! hn
    exact ht.not_ge (sum_nonpos fun i _ => hn i)
  obtain ⟨k,hk⟩ := he
  have hw := Real.sqrt_pos.mpr hk
  refine ⟨fun i => D i k/√(D k k),k,(div_pos hk hw).ne',fun i j => ?_⟩
  have hu := sub_eq_zero.mp (hp i j k)
  rw [div_mul_div_comm,← sq,Real.sq_sqrt hk.le,eq_div_iff hk.ne',hu,hs k j]

theorem Leading.factor (hd : Leading F h a D)
    (hs : ∀ᶠ x in 𝓝[≠] a, (F x)ᵀ=F x)
    (ht : poleSign h a F) (hp : MinorOrder s h F) (ha : a ∈ s)
    (hn : a≠0 ∨ h=0) : ∃ u : Column, ∀ i j, D i j = u i*u j := by
  obtain ⟨u,_,_,hu⟩ := unit_factor (hd.symmetric hs) (hd.positive ht hn) (hd.minors hp ha)
  exact ⟨u,hu⟩

theorem Leading.opposite (hd : Leading F h 0 D)
    (hs : ∀ᶠ x in 𝓝[≠] 0, (F x)ᵀ=F x)
    (ht : poleSign h 0 F) (hp : MinorOrder s h F) (ha : 0 ∈ s)
    (hn : h≠0) : ∃ u : Column, ∀ i j, D i j = -(u i*u j) := by
  have h₁ (i j : Fin 3) : (-D) i j = (-D) j i := by
    simp only [Matrix.neg_apply,hd.symmetric hs i j]
  have h₂ (i j k : Fin 3) : pivot i j k (-D) = 0 := by
    simpa [pivot] using hd.minors hp ha i j k
  obtain ⟨u,_,_,hu⟩ := unit_factor h₁ (hd.negative ht hn) h₂
  exact ⟨u,fun i j => neg_eq_iff_eq_neg.mp (hu i j)⟩

/-- Write the next coefficient as u vᵀ + v uᵀ by pivoting at a
nonzero component of the leading column. -/
private theorem polarize (u : Column) {k : Fin 3} (hk : u k ≠ 0)
    (hu : ∀ i j, D i j = u i*u j) (hs : ∀ i j, R i j = R j i)
    (he : ∀ i j, R i j*D k k + D i j*R k k - R i k*D k j - D i k*R k j = 0) :
    ∃ v : Column, ∀ i j, R i j = u i*v j+v i*u j := by
  refine ⟨fun i => R i k/u k - u i*R k k/(2*u k^2),fun i j => ?_⟩
  have h₁ := he i j
  rw [hu,hu,hu,hu,hs k j] at h₁
  field_simp
  linarith only [h₁]

/-- The two slots have signs + and −. Their difference factors the
double pole and their signed sum of squares gives the simple part. -/
theorem Leading.split (hd : Leading F 0 0 D) (hr : Subleading F D R)
    (hs : ∀ᶠ x in 𝓝[≠] 0, (F x)ᵀ=F x)
    (ht : poleSign 0 0 F) (hp : MinorOrder s 0 F) (ha : 0 ∈ s) :
    ∃ m n : Column, (∀ i j, D i j = (m i-n i)*(m j-n j)) ∧
      ∀ i j, R i j = m i*m j-n i*n j := by
  obtain ⟨u,k,hk,hu⟩ := unit_factor (hd.symmetric hs) (hd.positive ht (.inr rfl))
    (hd.minors hp ha)
  obtain ⟨v,hv⟩ := polarize u hk hu (hd.next_symmetric hr hs)
    (fun i j => hd.tangent hr hp ha i j k)
  refine ⟨fun i => v i+u i/2,fun i => v i-u i/2,fun i j => ?_,fun i j => ?_⟩
  · rw [hu]; ring
  · rw [hv]; ring

end TruthMines.Results.VacuumLens
