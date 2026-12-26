module

public import TruthMines.Results.LefschetzPrimitiveLifting.Intersection
public import TruthMines.Results.LefschetzPrimitiveLifting.Signed

/-!
# Compatibility with contraction and tensor powers

First take the contraction of a rational correspondence with a parity
factor inserted. Then extend by linearity to the image over K.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {m n : ℕ}
  {R : Subalgebra ℚ (End K (ι → K))} {N : Subalgebra ℚ (End K (Power K ι m))}
  {z h e f ε : End K (ι → K)} {D : End K (End K (ι → K))}
  {s δ : End K (Power K ι m)} {Dt : End K (End K (Power K ι m))}

local notation "P" => place K ι
local notation "T" => trace K (Power K ι m)

namespace Compatible

variable (hc : Compatible n R h e ε D m N δ Dt)

include hc

omit [Fintype ι] in
theorem first_hull (a : End K (ι → K)) (ha : a ∈ linearHull R) :
    TensorProduct.map a 1 ∈ linearHull N := by
  change a ∈ (linearHull R).toSubmodule at ha
  rw [← linearHull_span] at ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact hc.system.system.le (hc.first x hx)
  | zero => rw [TensorProduct.map_zero_left]; exact (linearHull N).zero_mem
  | add x y _ _ hx hy => rw [TensorProduct.map_add_left]; exact (linearHull N).add_mem hx hy
  | smul c x _ hx => rw [TensorProduct.map_smul_left]; exact (linearHull N).smul_mem hx _

omit [Fintype ι] in
/-- Contract xδ and put ε at the right of its contraction. Cyclicity
then removes both parity operators, even for tests that are not even. -/
theorem ordinary (hr : Correspondences n R h e ε D)
    {x : End K (Power K ι m)} (hx : x ∈ N) :
    ∃ a ∈ R, ∀ b : End K (ι → K), T (TensorProduct.map b 1 * x) = trace K _ (b*a) := by
  obtain ⟨a, ha, ht⟩ := hc.contraction _ (N.mul_mem hx hc.system.parity_mem)
  refine ⟨a * ε, R.mul_mem ha hr.parity_mem, ?_⟩
  intro b
  have he := ht b
  rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, hc.system.parity_sq, mul_one,
    mul_assoc ε, trace_mul_comm K ε, mul_assoc] at he
  exact he

omit [Fintype ι] in
theorem partial_trace (hr : Correspondences n R h e ε D) :
    partialTraceClosed (linearHull R) (linearHull N) := by
  intro x hx
  change x ∈ (linearHull N).toSubmodule at hx
  rw [← linearHull_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,ht⟩ := hc.ordinary hr hx
    exact ⟨a, hr.system.le ha, ht⟩
  | zero => exact ⟨0, (linearHull R).zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ht⟩ := hx
    obtain ⟨b, hb, hu⟩ := hy
    exact ⟨a+b, (linearHull R).add_mem ha hb, fun c => by rw [mul_add, map_add, ht, hu,
      mul_add, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, ht⟩ := hx
    exact ⟨c • a, (linearHull R).smul_mem ha _, fun b => by rw [mul_smul_comm, map_smul, ht,
      mul_smul_comm, map_smul]⟩

omit [Fintype ι] in
theorem place_mem (σ : Perm (Fin m)) : TensorProduct.map 1 (P σ) ∈ linearHull N :=
  hc.system.system.le (hc.permutations σ)

omit [Fintype ι] in
theorem tensor_mem (hz : z ∈ R) (σ : Perm (Fin m)) : TensorProduct.map z (P σ) ∈ N := by
  simpa only [← TensorProduct.map_mul, mul_one, one_mul] using
    N.mul_mem (hc.first _ hz) (hc.permutations σ)

omit [CharZero K] hc in
theorem total_raise (hhe : ⁅h, e⁆ = (2 : K) • e) :
    ⁅total m h, total m e⁆ = (2 : K) • total m e := by
  rw [total_bracket, hhe, total_smul]

theorem repair_power (hf : f ∈ R) (hhe : ⁅h,e⁆ = (2 : K) • e)
    (hhf : ⁅h,f⁆ = (-2 : K) • f) (hef : ⁅e,f⁆ = h) : repair N (total m h) (total m e) δ Dt :=
  hc.system.repair_of_lowering (hc.diagonal _ hf) (total_raise hhe)
    (by rw [total_bracket, hhf, total_smul]) (by rw [total_bracket, hef])

end Compatible
end
end TruthMines.Results.LefschetzPrimitiveLifting
