module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpinContraction

/-!
# Uniqueness and an all-angle action gap for two fused observations

The contraction is only needed in the caps. An exact expansion in the
ambient space gives a global action comparison with all unit competitors
having the same frozen values. The fields and linear interactions need
no assumption of ferromagnetism.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpin

open scoped InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Network

variable (M : Network ι E)

def pair (z u : ι → E) := ∑ i, ⟪z i, M.near u i⟫_ℝ

def energy (z : ι → E) := -(∑ i, ⟪z i,M.H i⟫_ℝ) - M.pair z z / 2

theorem pair_symm (z u : ι → E) : M.pair z u = M.pair u z := by
  simp only [pair, near, inner_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => M.adj j i _ _

theorem pair_bound (z : ι → E) : M.pair z z ≤ ∑ i, M.row i * ‖z i‖^2 := by
  have h (i j : ι) : 2*⟪z i,M.J i j (z j)⟫_ℝ ≤
      M.w i j*‖z i‖^2+M.w i j*‖z j‖^2 := by
    have t := (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (M.bound i j (z j)) (norm_nonneg (z i)))
    linarith only [t, mul_nonneg (M.nonneg i j) (sq_nonneg (‖z i‖-‖z j‖))]
  have h₁ : (∑ i, ∑ j, M.w i j*‖z i‖^2) = ∑ i, M.row i * ‖z i‖^2 := by
    simp only [row, Finset.sum_mul]
  have h₂ : (∑ i, ∑ j, M.w i j*‖z j‖^2) = ∑ i, M.row i * ‖z i‖^2 := by
    rw [Finset.sum_comm, ← h₁]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [M.symm]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hu
  rw [h₁, h₂] at hu
  simp only [pair, near, inner_sum]
  linarith only [hu]

theorem shift (z u : ι → E) :
    2 * (M.energy z - M.energy u) =
      (∑ i, -2 * ⟪z i-u i, M.force u i⟫_ℝ) - M.pair (z-u) (z-u) := by
  have hs := M.pair_symm z u
  simp only [energy, pair, force, near, Pi.sub_apply, map_sub, inner_sum, inner_add_right,
    inner_sub_left, inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hs ⊢
  linarith only [hs]

end Network

/-- Competitors have the frozen data but no angular restriction. -/
def admissible (A : Set ι) (x z : ι → E) : Prop :=
  ∀ i, ‖z i‖ = 1 ∧ (i ∉ A → z i = x i)

private theorem polar {u z v : E} (hu : ‖u‖=1) (hz : ‖z‖=1) (hv : ‖v‖ • u = v) :
    -2 * ⟪z-u,v⟫_ℝ = ‖v‖ * ‖z-u‖^2 := by
  have he := congrArg (fun w => ⟪z-u,w⟫_ℝ) hv
  rw [real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq, hu] at he
  rw [norm_sub_sq_real, hu, hz]
  linarith only [he]

namespace Cert

variable {M : Network ι E} {p : Params} {A : Set ι} {x z u : ι → E} (H : Cert M p A x)

include H

theorem gap (hu : u ∈ caps p A x) (hf : M.update A x u = u) (hz : admissible A x z) :
    (∑ i, (p.m+p.ρ*M.row i) * ‖z i-u i‖^2) ≤ 2 * (M.energy z - M.energy u) := by
  have hl (i : ι) : (p.m+p.ρ*M.row i) * ‖z i-u i‖^2 + M.row i * ‖z i-u i‖^2 ≤
      -2 * ⟪z i-u i, M.force u i⟫_ℝ := by
    by_cases hi : i ∈ A
    · have hpos := H.lower hu hi
      have hp : 0 < ‖M.force u i‖ := by
        nlinarith only [hpos, p.mpos, p.extra, M.row_nonneg i]
      have hf' : dir (M.force u i) = u i := by
        simpa [Network.update, hi] using congrFun hf i
      have he := norm_smul_dir hp
      rw [hf'] at he
      rw [polar (hu i).1 (hz i).1 he]
      linarith only [mul_le_mul_of_nonneg_right hpos (sq_nonneg ‖z i-u i‖)]
    · simp [(hz i).2 hi, (hu i).2.2 hi]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_add_distrib] at hsum
  have hb := M.pair_bound (z-u)
  simp only [Pi.sub_apply] at hb
  rw [M.shift]
  linarith only [hsum, hb]

theorem global [CompleteSpace E] :
    ∃ u ∈ caps p A x, M.update A x u = u ∧
      (∀ n : ℕ, dist ((M.update A x)^[n] x) u ≤ 2*p.rate^n) ∧
      (∀ z, admissible A x z →
        (∑ i, (p.m+p.ρ*M.row i) * ‖z i-u i‖^2) ≤ 2*(M.energy z - M.energy u)) ∧
      (∀ z, admissible A x z → M.energy z ≤ M.energy u → z = u) := by
  obtain ⟨u,hu,hf⟩ := H.fixed
  refine ⟨u,hu,hf,fun n => H.accuracy n hu hf,fun z => H.gap hu hf,?_⟩
  intro z hz he
  have hs := H.gap hu hf hz
  have hp (i : ι) : 0 < p.m+p.ρ*M.row i :=
    add_pos_of_pos_of_nonneg p.mpos (mul_nonneg p.extra.le (M.row_nonneg i))
  funext i
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => (p.m+p.ρ*M.row j) * ‖z j-u j‖^2)
    (fun j _ => mul_nonneg (hp j).le (sq_nonneg _)) (Finset.mem_univ i)
  by_contra hn
  have hh := mul_pos (hp i) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)
  linarith only [hs, he, h, hh]

end Cert

end TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpin
