module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Widths
public import TruthMines.Results.DistributedReadoutBarrier.OpenChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At large relative injection scale the kernel is close to the raw
kernel. We normalize the filter to one on the double-fault sector. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G H : Op α} {C : Dressed α} {ε μ ρ : ℝ}


@[expose] public def bellFactor (s : Bool) (ρ : ℝ) : ℝ := if s then ρ⁻¹ else 1

@[expose] public def Dressed.shift (C : Dressed α) (ρ : ℝ) (u : α → ℂ) : α → ℂ :=
  fun p => ((bellFactor (C.left p) ρ * bellFactor (C.right p) ρ : ℝ) : ℂ) * u p

omit [Fintype α] in
private theorem shift_eq (C : Dressed α) (hr : 0 < ρ) (u : α → ℂ) :
    C.shift ρ (((ρ : ℂ)^2) • u) = attenuation ρ C.left C.right u := by
  have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  funext p
  cases hs : C.left p <;> cases ht : C.right p <;>
    simp [Dressed.shift, bellFactor, hs, ht, attenuation] <;> field_simp
  ring_nf
  simp

public theorem Dressed.shift_kernel (hC : C.valid ρ μ) (hr : 0 < ρ) (v : α → ℂ) :
    C.phys *ᵥ v = 0 ↔ ∃ u, C.raw *ᵥ u = 0 ∧ v = C.shift ρ u := by
  rw [hC.2.2.2.2.1]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨((ρ:ℂ)^2) • u,?_,(shift_eq C hr u).symm⟩
    rw [Matrix.mulVec_smul, hu, smul_zero]
  · rintro ⟨u,hu,rfl⟩
    have h0 : (ρ : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
    refine ⟨((ρ:ℂ)^2)⁻¹ • u,?_,?_⟩
    · rw [Matrix.mulVec_smul, hu, smul_zero]
    · rw [← shift_eq C hr, smul_inv_smul₀ h0]

private theorem factor_diff (s t : Bool) (ρ : ℝ) :
    (1 - bellFactor s ρ * bellFactor t ρ)^2 ≤ 3 *
      ((if s then (1-ρ⁻¹)^2 else 0) + (if t then (1-ρ⁻¹)^2 else 0) +
        (if s && t then (1-ρ⁻¹)^4 else 0)) := by
  cases s <;> cases t <;> simp only [bellFactor, Bool.false_eq_true, ite_false, ite_true,
    Bool.false_and, Bool.true_and] <;>
    nlinarith [sq_nonneg (1-ρ⁻¹), sq_nonneg ((1-ρ⁻¹)*(2-ρ⁻¹))]

private theorem shift_norm (C : Dressed α) (ρ : ℝ) (u : α → ℂ) :
    vectorNormSq (u - C.shift ρ u) ≤
      3 * ((1-ρ⁻¹)^2 * sector C.left u + (1-ρ⁻¹)^2 * sector C.right u +
        (1-ρ⁻¹)^4 * sector (both C.left C.right) u) := by
  unfold vectorNormSq sector
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [Pi.sub_apply, Dressed.shift, ← one_sub_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply le_trans (mul_le_mul_of_nonneg_right (factor_diff (C.left p) (C.right p) ρ) (sq_nonneg _))
  cases hs : C.left p <;> cases ht : C.right p <;>
    simp [both,hs,ht] <;> exact le_of_eq (by ring)

private theorem opt_bound {s : α → Bool} (h : optionalChart G s μ) (hm : 0 ≤ μ)
    {v : α → ℂ} (hv : G *ᵥ v = 0) : sector s v ≤ μ * vectorNormSq v := by
  rcases h with h|h
  · have hn : 0 ≤ vectorNormSq v := sum_nonneg fun _ _ => sq_nonneg _
    simpa [sector, h] using mul_nonneg hm hn
  · exact chart_bound h hv

private theorem scaled (hr : 0 < ρ) (hm : 0 ≤ μ) (ht : μ ≤ ε^2)
    (hb : μ ≤ ε^2 * ρ^2) : (1-ρ⁻¹)^2 * μ ≤ ε^2 := by
  have h : (1-ρ⁻¹)^2 * μ * ρ^2 = (ρ-1)^2 * μ := by field_simp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  rw [h]
  rcases le_total ρ 1 with hl|hl
  · exact (mul_le_of_le_one_left hm (by nlinarith : (ρ-1)^2 ≤ 1)).trans hb
  · rw [mul_comm]
    exact mul_le_mul ht (by nlinarith) (sq_nonneg _) (sq_nonneg _)

public theorem Dressed.near (hC : C.valid ρ μ) (hr : 0 < ρ) (hm : 0 ≤ μ)
    (ht : μ ≤ ε^2) (hb : μ ≤ ε^2 * ρ^2) (hε : 0 < ε) (hε' : 6*ε ≤ 1)
    {u : α → ℂ} (hu : C.raw *ᵥ u = 0) :
    vectorNormSq (u - C.shift ρ u) ≤ (3*ε)^2 * vectorNormSq u := by
  obtain ⟨hs,hs',hst⟩ := hC.2.2.2.2.2
  have hv : 0 ≤ vectorNormSq u := sum_nonneg fun _ _ => sq_nonneg _
  have h := scaled hr hm ht hb
  have h2 : (1-ρ⁻¹)^4 * μ^2 ≤ ε^2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans
      (pow_le_of_le_one (by positivity) (by nlinarith) (by decide))
  apply le_trans (shift_norm C ρ u)
  have step (x a k u' : ℝ) (hk : 0 ≤ k)
      (hx : x ≤ a * u') (hh : k*a ≤ ε^2) (hp : 0 ≤ u') :
      k*x ≤ ε^2 * u' := by
    apply le_trans (mul_le_mul_of_nonneg_left hx hk)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh hp
  have h1 := step _ _ _ _ (sq_nonneg _) (opt_bound hs hm hu) h hv
  have h3 := step _ _ _ _ (sq_nonneg _) (opt_bound hs' hm hu) h hv
  have h4 := step _ _ ((1-ρ⁻¹)^4) _ (by positivity) (opt_bound hst (sq_nonneg _) hu) h2 hv
  linarith

end
end TruthMines.Results.DistributedReadoutBarrier
