module
public import TruthMines.Results.DistributedReadoutBarrier.PhysicalSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp Rayleigh comparison at distance δ between projection kernels. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {δ : ℝ}


namespace SharpAngle

variable {G H : Op α}

private def cross (a b : α → ℂ) := (overlap a b).re + (overlap b a).re

private theorem minus (a b : α → ℂ) (r : ℝ) :
    vectorNormSq (a - (r:ℂ) • b) =
      vectorNormSq a + r^2 * vectorNormSq b - r * cross a b := by
  rw [← norm_self, ← norm_self, ← norm_self]
  unfold cross overlap
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem plus (a b : α → ℂ) :
    vectorNormSq (a+b) = vectorNormSq a + vectorNormSq b + cross a b := by
  rw [← norm_self, ← norm_self, ← norm_self]
  unfold cross overlap
  simp only [star_add, add_dotProduct, dotProduct_add, Complex.add_re]
  ring

private theorem subtract (a b : α → ℂ) :
    vectorNormSq (a-b) = vectorNormSq a + vectorNormSq b - cross a b := by
  simpa using minus a b 1

private theorem cross_bound {a b : α → ℂ} (ht : 0 ≤ δ)
    (ha : vectorNormSq a ≤ δ^2 * vectorNormSq b) (y : α → ℂ) :
    cross a y ≤ δ * (vectorNormSq b + vectorNormSq y) := by
  rcases ht.eq_or_lt with he|he
  · subst δ
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at ha ⊢
    have hz : a = 0 := by
      have hn := le_antisymm ha (vnorm_nonneg _)
      unfold vectorNormSq at hn
      funext i
      have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hn i (mem_univ i)
      simpa using hi
    simp [hz, cross, overlap]
  · have hn := vnorm_nonneg (a - (δ:ℂ) • y)
    rw [minus] at hn
    apply le_of_mul_le_mul_left _ he
    linarith

private theorem kernel_bound (hh : H.IsHermitian)
    {a v : α → ℂ} (hv : H *ᵥ v = 0) (ht : 0 ≤ δ)
    (ha : vectorNormSq (a - v) ≤ δ^2 * vectorNormSq a) (x : α → ℂ) :
    cross a (H *ᵥ x) ≤ δ * (vectorNormSq a + vectorNormSq (H *ᵥ x)) := by
  have he : cross (a - v) (H *ᵥ x) = cross a (H *ᵥ x) := by
    have h1 : star v ⬝ᵥ (H *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec]
      have e := Matrix.star_mulVec H v
      rw [hh.eq, hv] at e
      rw [← e, star_zero, zero_dotProduct]
    have h2 : star (H *ᵥ x) ⬝ᵥ v = 0 := by
      rw [Matrix.star_mulVec, hh.eq, ← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
    unfold cross overlap
    rw [star_sub, sub_dotProduct, dotProduct_sub, h1, h2, sub_zero, sub_zero]
  rw [← he]
  exact cross_bound ht ha _

private theorem cross_add (a b c : α → ℂ) :
    cross (a+b) c = cross a c + cross b c := by
  unfold cross overlap
  simp only [star_add, add_dotProduct, dotProduct_add, Complex.add_re]
  ring

private theorem sum_bound {x a b : α → ℂ} (ht : 0 ≤ δ)
    (ha : vectorNormSq (x-a) = vectorNormSq x - vectorNormSq a)
    (hb : vectorNormSq (x-b) = vectorNormSq x - vectorNormSq b)
    (hh : cross a b ≤ δ * (vectorNormSq a + vectorNormSq b)) :
    vectorNormSq a + vectorNormSq b ≤ (1+δ) * vectorNormSq x := by
  rw [subtract] at ha hb
  have h1 : cross a x = 2 * vectorNormSq a := by
    rw [show cross a x = cross x a by exact add_comm _ _]
    linarith
  have h2 : cross b x = 2 * vectorNormSq b := by
    rw [show cross b x = cross x b by exact add_comm _ _]
    linarith
  have hn := vnorm_nonneg ((a+b) - ((1+δ:ℝ):ℂ) • x)
  rw [minus, plus, cross_add, h1, h2] at hn
  apply le_of_mul_le_mul_left _ (show 0 < 1+δ by positivity)
  linarith

public theorem compare (hg : G.IsHermitian) (gp : G * G = G)
    (hh : H.IsHermitian) (hp : H * H = H) (ht : 0 ≤ δ)
    (close : ∀ u, G *ᵥ u = 0 → ∃ v, H *ᵥ v = 0 ∧
      vectorNormSq (u-v) ≤ δ^2 * vectorNormSq u) (x : α → ℂ) :
    energy H x ≤ energy G x + δ * vectorNormSq x := by
  let a := x - G *ᵥ x
  have hc : G *ᵥ a = 0 := by
    unfold a
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, gp, sub_self]
  obtain ⟨v,hv,hd⟩ := close a hc
  obtain ⟨g1,g2⟩ := energy_proj hg gp x
  obtain ⟨h1,h2⟩ := energy_proj hh hp x
  have ha : vectorNormSq (x-a) = vectorNormSq x - vectorNormSq a := by
    rw [show x-a = G *ᵥ x from sub_sub_cancel _ _]
    unfold a
    linarith
  rw [h1] at h2
  have he := sum_bound ht ha h2 (kernel_bound hh hv ht hd x)
  unfold a at he
  linarith

end SharpAngle

end
end TruthMines.Results.DistributedReadoutBarrier
