module

public import TruthMines.Results.CMLehmer.Radial

/-!
# A sharper archimedean comparison

Retain the energy surplus of the reflected pair in each row.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CMLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Emb Real Core.NumberTheory.MahlerMeasure.LogKernel
open scoped Classical
open scoped ComplexConjugate

variable {x y : A}

private def slack (σ : A →+* ℂ) (D : ℝ) (x y : A) :=
  pair x y ⟨none,σ⟩ + 1/D + (if x=y then log (D+1) else 0) -
    kernel (point (1/D) (σ x)) (point (1/D) (σ y))

private lemma slack_nonneg (σ : A →+* ℂ) {D : ℝ} (hd : 0 < D)
    {z : A} (hy : y ∈ packet x) (hz : z ∈ packet x) : 0 ≤ slack σ D y z :=
  sub_nonneg.mpr (arch_pair σ hd (f := id) Function.injective_id.injOn hy hz)

private lemma row (σ : A →+* ℂ) {D : ℝ} (hd : 0 < D) (hx : x ≠ 0)
    (hy : y ∈ packet x) (L : ℝ) :
    L * mark y ⟨none,σ⟩ ≤ (∑ z ∈ packet x, slack σ D y z) +
      (2*exp (L+log (D+1))) *
        (localHeight y ⟨none,σ⟩ + localHeight y⁻¹ ⟨none,σ⟩) := by
  let v : Emb A := ⟨none,σ⟩
  have hn := fun z (hz : z ∈ packet x) ↦ slack_nonneg σ hd hy hz
  change L * (if none = (none : Option Nat.Primes) ∧ ‖σ y‖ ≠ 1 then 1 else 0) ≤ _
  by_cases h : ‖σ y‖ = 1
  · rw [ite_eq_right (fun he ↦ he.2 h),mul_zero]
    have hh (a : A) : 0 ≤ localHeight a v := v.logsAff_nonneg Set.finite_range_const
    exact add_nonneg (sum_nonneg hn) (mul_nonneg (by positivity) (add_nonneg (hh _) (hh _)))
  rw [ite_eq_left ⟨rfl,h⟩,mul_one]
  have hy0 : y ≠ 0 := by
    obtain ⟨g,rfl|rfl⟩ := packet_mem hy <;> simp [hx]
  obtain ⟨z,hz,he⟩ := packet_reflect σ hy
  have hne := reflect_ne σ hy0 h he
  have H := reflect_gain σ hy0 hne he (L+log (D+1))
  have hs := single_le_sum (f := slack σ D y) hn hz
  refine le_trans ?_ (add_le_add_left hs _)
  rw [slack,ite_eq_right hne]
  linarith [kernel_bound hd (σ y) (σ z),show 0 ≤ 1/D by positivity]

private lemma slack_sum (σ : A →+* ℂ) (x : A) :
    let D : ℝ := #(packet x)
    ∑ y ∈ packet x, ∑ z ∈ packet x, slack σ D y z ≤
      (∑ y ∈ packet x, ∑ z ∈ packet x, pair y z ⟨none,σ⟩) + D*(1+log (D+1)) := by
  dsimp only
  have hd : 0 < (#(packet x):ℝ) := Nat.cast_pos.mpr (card_pos x)
  have he := energy_nonneg (s := packet x)
    (f := fun y ↦ point (1/(#(packet x):ℝ)) (σ y))
    (fun _ _ ↦ point_inside (by positivity) _)
  unfold energy at he
  simp only [slack,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
  rw [sum_congr rfl (fun y (hy : y ∈ packet x) ↦
    ite_eq_left (t := log (#(packet x)+1:ℝ)) (e := (0:ℝ)) hy),sum_const,
    nsmul_eq_mul,mul_one_div,div_self hd.ne']
  linarith

theorem pointwise (hx : x ≠ 0) (L : ℝ) (v : Emb A) :
    let D : ℝ := #(packet x)
    (∑ y ∈ packet x, L * mark y v) ≤
      (∑ y ∈ packet x, ∑ z ∈ packet x, pair y z v) +
      (∑ y ∈ packet x, 2*exp (L+log (D+1)) * (localHeight y v + localHeight y⁻¹ v)) +
      v.arch (D*(1+log (D+1))) := by
  by_cases hv : v.base = none
  · obtain ⟨q,σ⟩ := v
    change q = none at hv
    subst q
    have H := sum_le_sum (fun y (hy : y ∈ packet x) ↦
      row σ (Nat.cast_pos.mpr (card_pos x)) hx hy L)
    rw [sum_add_distrib] at H
    dsimp only
    rw [arch,ite_eq_left rfl,add_right_comm]
    exact H.trans (add_le_add_left (slack_sum σ x) _)
  dsimp only
  simp only [arch,hv,mark,false_and,ite_false,mul_zero,sum_const_zero,add_zero]
  have hh (a : A) : 0 ≤ localHeight a v := v.logsAff_nonneg Set.finite_range_const
  exact add_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ pair_finite _ _ hv)
    (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (add_nonneg (hh _) (hh _)))

end TruthMines.Results.CMLehmer
