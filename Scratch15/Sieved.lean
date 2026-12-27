module
public import Scratch15.Signs
public import Scratch15.ConeSelmer

/-! Local projective weights and pointwise limits of the matrices
indexed by the actual Selmer group. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open scoped Classical

namespace Projection.Sieved

section Weight
variable {X : Type} [Fintype X]

def wt (U : Finset X) (t : ℝ) (x : X) :=
  if x ∈ U then 1 + (t - Fintype.card X) / U.card else 1

/-- U is the set of directions without a lift. -/
theorem local_total (U : Finset X) (h : U.Nonempty) (t : ℝ) :
    ∑ x, wt U t x = t := by
  have hh : (U.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  have he (x : X) : wt U t x =
      (1:ℝ) + if x ∈ U then (t - Fintype.card X)/U.card else 0 := by
    simp [wt,apply_ite (fun y : ℝ => 1+y)]
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_div_cancel₀ _ hh]
  ring

theorem next_total (U : Finset X) (h : U.Nonempty) (p : ℕ) :
    ∑ x : X × Fin p, wt U 1 x.1 = (p:ℝ) := by
  rw [Fintype.sum_prod_type_right]
  simp [local_total U h]

end Weight

section Projector
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
  (p : G →+ H)
def kernel (g : G) : ℝ :=
  if p g = 0 then (Nat.card p.ker:ℝ)⁻¹ else 0

theorem total : ∑ g, kernel p g = 1 := by
  have hn : (Nat.card p.ker:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : (Finset.univ.filter (fun g => p g = 0)).card = Nat.card p.ker := by
    rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    rfl
  simp only [kernel,← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,hc]
  exact mul_inv_cancel₀ hn

theorem convolve (g : G) :
    ∑ x, kernel p x * kernel p (g-x) = kernel p g := by
  have he (x : G) : kernel p x * kernel p (g-x) = kernel p x * kernel p g := by
    by_cases hx : p x = 0 <;> simp [kernel,hx]
  simp_rw [he]
  rw [←Finset.sum_mul,total,one_mul]

theorem matrix_limit (f : ℝ → G → ℝ) (C : ℝ)
    (hf : ∀ g, Tendsto (fun t => f t g) atTop (𝓝 (C * kernel p g))) (g : G) :
    Tendsto (fun t => ∑ x, f t x * f t (g-x)) atTop (𝓝 (C^2 * kernel p g)) := by
  rw [←convolve p g, Finset.mul_sum]
  refine tendsto_finsetSum _ fun x _ => ?_
  simpa only [mul_mul_mul_comm C _ C,← sq] using (hf x).mul (hf (g-x))

end Projector

variable (F : IntermediateField ℚ ℂ) [NumberField F] (W : WeierstrassCurve F)
  [W.IsElliptic] {n : ℕ}

theorem exact_size (hn : n ≠ 0) :
    Nat.card (selmerProjection F W n hn).ker =
      n ^ Module.finrank ℤ (BasePoints W) *
        Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker := by
  let : Finite (pointShaN F W n) := finite_pointShaN F W hn
  let : Nonempty (pointShaN F W n) := ⟨0⟩
  let p := selmerProjection F W n hn
  have ht := AddSubgroup.card_mul_index p.ker
  have hs : Function.Surjective p := (pointSelmer_shortExact F W n hn).2.2
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,
    AddSubgroup.card_top,card_pointSelmerN F W hn] at ht
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos ht

theorem selmer_limit (hn : n ≠ 0)
    [Fintype (pointSelmerN F W n)]
    (f : ℝ → pointSelmerN F W n → ℝ) (C : ℝ)
    (hf : ∀ g, Tendsto (fun t => f t g) atTop
      (𝓝 (C * kernel (selmerProjection F W n hn) g))) :
    Tendsto (fun t =>
      (Nat.card (selmerProjection F W n hn).ker : ℝ)^2 *
          (∑ g, f t g * f t (-g)) / Nat.card (pointSelmerN F W n)) atTop
        (𝓝 (C^2 / Nat.card (pointShaN F W n))) := by
  let p := selmerProjection F W n hn
  have hs := matrix_limit p f C hf 0
  simp only [zero_sub] at hs
  have h := (hs.const_mul ((Nat.card p.ker : ℝ)^2)).div_const
    (Nat.card (pointSelmerN F W n):ℝ)
  have ht := AddSubgroup.card_mul_index p.ker
  have hu : Function.Surjective p := (pointSelmer_shortExact F W n hn).2.2
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hu,AddSubgroup.card_top] at ht
  have hn' : (Nat.card p.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he : (Nat.card p.ker : ℝ)^2 * (C^2 * kernel p 0) / Nat.card (pointSelmerN F W n) =
      C^2 / Nat.card (pointShaN F W n) := by
    rw [←ht,Nat.cast_mul,kernel, map_zero, ite_eq_left rfl]
    field_simp
  rw [he] at h
  exact h

end Projection.Sieved
