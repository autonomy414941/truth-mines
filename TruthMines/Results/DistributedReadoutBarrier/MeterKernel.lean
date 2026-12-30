module
public import TruthMines.Results.DistributedReadoutBarrier.MeterNorm
public import TruthMines.Results.DistributedReadoutBarrier.ReflectionCompare
public import TruthMines.Results.DistributedReadoutBarrier.PortPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Transport each kernel, in both directions, through an omitted-port phase. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Meter α β} {f g : β → ℂ}


namespace Meter

variable {z : Fin M.symbols → ℂ} {ρ : ℂ} {δ : ℝ}

/-- A feasible common extension and an extension for every restricted test. -/
@[expose] public def smooth (M : Meter α β) (f : β → ℂ) : Prop :=
  M.ports.fits f ∧ M.ports.ignores ∅ f ∧
    ∀ F : Finset (Fin M.ports.count), F.card < M.ports.d →
      ∃ g : β → ℂ, M.ports.fits g ∧ M.ports.ignores F g ∧
        ∀ x, ‖f x - g x‖ ≤ Real.pi * F.card / M.ports.d

omit [DecidableEq α] [Fintype α] in
private theorem phase_bound {a : ℝ} (hd : ∀ j, ‖f j - g j‖ ≤ a)
    (x : β → ℂ) :
    vectorNormSq (Matrix.diagonal f *ᵥ x - Matrix.diagonal g *ᵥ x) ≤
      a^2 * vectorNormSq x := by
  unfold vectorNormSq
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, ← sub_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd _) _) (sq_nonneg _)

private theorem diff_norm (h : M.valid) (hf : M.ports.fits f) (hg : M.ports.fits g)
    (hz : (∑ y, star (z y) * z y) = 1) (ρ : ℂ) (x : β → ℂ) :
    vectorNormSq (M.reflection f *ᵥ (M.dress ρ z false *ᵥ x) -
      M.dress ρ z true *ᵥ (Matrix.diagonal g *ᵥ x)) =
      ‖ρ‖^2 * vectorNormSq (Matrix.diagonal f *ᵥ x - Matrix.diagonal g *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, refl_dress h hf, ← Matrix.mulVec_mulVec, dress,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    same_clean h hf, same_clean h hg, add_sub_add_right_eq_sub,
    ← smul_sub, ← Matrix.mulVec_sub, norm_scalar, raw_isometry h hz]

public theorem transport (h : M.valid) (hf : M.ports.fits f) (hg : M.ports.fits g)
    (hz : (∑ y, star (z y) * z y) = 1) {a : ℝ} (ha : 0 ≤ a)
    (hc : Real.sqrt 2 * a ≤ δ) (hd : ∀ j, ‖f j - g j‖ ≤ a) (ρ : ℂ) (x : β → ℂ) :
    vectorNormSq (M.reflection f *ᵥ (M.dress ρ z false *ᵥ x) -
      M.dress ρ z true *ᵥ (Matrix.diagonal g *ᵥ x)) ≤
      δ^2 * vectorNormSq (M.dress ρ z false *ᵥ x) := by
  rw [diff_norm h hf hg hz]
  have hl := mul_le_mul_of_nonneg_left (filter_lower h hf ρ hz x) (sq_nonneg a)
  have hp := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hp
  apply (mul_le_mul_of_nonneg_left (phase_bound hd x) (sq_nonneg ‖ρ‖)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (vnorm_nonneg _))
  linarith

public theorem paired_kernels (h : M.valid) (hs : M.smooth f) {G H : Op α}
    (hp : M.active G H δ) :
    (∀ u, G *ᵥ u = 0 → ∃ v, H *ᵥ v = 0 ∧
      vectorNormSq (M.reflection f *ᵥ u - v) ≤ δ^2 * vectorNormSq u) ∧
    (∀ v, H *ᵥ v = 0 → ∃ u, G *ᵥ u = 0 ∧
      vectorNormSq (M.reflection f *ᵥ v - u) ≤ δ^2 * vectorNormSq v) := by
  obtain ⟨_,_,_,_,F,K,ρ,z,hF,hc,_,hz,hK,h1,h2⟩ := hp
  obtain ⟨g,hg,hi,hd⟩ := hs.2.2 F hF
  have hb := transport h hs.1 hg hz (by positivity) hc hd ρ
  constructor
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := (h1 u).mp hu
    exact ⟨_, (h2 _).mpr ⟨_, hK g hi x hx, rfl⟩, hb x⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := (h2 v).mp hv
    let y := (Matrix.diagonal g)ᴴ *ᵥ x
    have hy : K y := by
      unfold y
      rw [Matrix.diagonal_conjTranspose]
      apply hK _ _ _ hx
      intro a b he
      simp only [Pi.star_apply, hi a b he]
    have he : Matrix.diagonal g *ᵥ y = x := by
      unfold y
      rw [Matrix.mulVec_mulVec, phase_inverse' hg, Matrix.one_mulVec]
    refine ⟨_,(h1 _).mpr ⟨y,hy,rfl⟩,?_⟩
    have ha := hb y
    have hn := match_size h hg ρ hz y
    rw [he] at ha hn
    rw [← SharpAngle.iso (M.refl_herm f) (refl_sq h hs.1) (_-_),
      Matrix.mulVec_sub, SharpAngle.twice (refl_sq h hs.1), hn]
    have rev (a b : α → ℂ) : vectorNormSq (a-b) = vectorNormSq (b-a) := by
      unfold vectorNormSq
      exact sum_congr rfl fun _ _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
    rw [rev]
    exact ha

end Meter

end
end TruthMines.Results.DistributedReadoutBarrier
