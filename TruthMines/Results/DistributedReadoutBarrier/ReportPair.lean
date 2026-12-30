module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Decoder
import Mathlib.Tactic.Ring

/-! An input symmetry of the decoder pairs every row after arbitrary
contractions on the other inputs, even with an entangled spectator. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G : Op α} {s k : ℕ} {w : α → ℕ}
  {r a : ℝ} {D : Decoder α}


@[expose] public def reportSum (w : α → ℕ) (f : ℕ → ℝ) (u : α → ℂ) : ℝ :=
  ∑ x, f (w x) * ‖u x‖^2

private theorem group_weights (w : α → ℕ) (f : ℕ → ℝ) (u : α → ℂ)
    (S : Finset ℕ) (hs : ∀ x, w x ∈ S) :
    reportSum w f u = ∑ n ∈ S, f n * vectorNormSq (fun x => if w x = n then u x else 0) := by
  unfold reportSum vectorNormSq
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (w x) (hs x)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

private theorem change_coordinates {β : Type} [Fintype β] (B : Matrix β α ℂ)
    (w : α → ℕ) (t : β → ℕ)
    (hb : ∀ u, vectorNormSq (B *ᵥ u) = vectorNormSq u)
    (ht : ∀ p x, B p x ≠ 0 → t p = w x)
    (f : ℕ → ℝ) (u : α → ℂ) : reportSum w f u = reportSum t f (B *ᵥ u) := by
  let S := univ.image w ∪ univ.image t
  have hs (x) : w x ∈ S := mem_union_left _ (mem_image_of_mem w (mem_univ x))
  have hs' (x) : t x ∈ S := mem_union_right _ (mem_image_of_mem t (mem_univ x))
  rw [group_weights w f u S hs, group_weights t f (B *ᵥ u) S hs']
  apply sum_congr rfl
  intro n _
  rw [← hb (fun x => if w x = n then u x else 0)]
  congr 2
  funext p
  simp only [Matrix.mulVec, dotProduct]
  by_cases h : t p = n
  · rw [ite_eq_left h]
    apply sum_congr rfl
    intro x _
    by_cases h0 : B p x = 0
    · simp [h0]
    · rw [ite_eq_left ((ht p x h0).symm.trans h)]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro x _
    by_cases h0 : B p x = 0
    · simp [h0]
    · simp [← ht p x h0,h]

variable {o i j t : ℕ} {T : Terminal o i j}

private theorem flip_slice (ht : T.covariant s)
    {v : Fin o × Fin t × Fin i → ℂ} {b : Fin j → Fin t → ℂ}
    (hv : ∀ y z x, v (y,z,x) = ∑ h, b h z * T.U y h x) (y : Fin o) (z : Fin t) :
    (∑ x, ‖v (T.flip y,z,x)‖^2) = ∑ x, ‖v (y,z,x)‖^2 := by
  let r := fun y => fun x => v (y,z,x)
  have h : r (T.flip y) = T.phase y • (T.A *ᵥ r y) := by
    funext x
    change v (T.flip y,z,x) = T.phase y * ∑ q, T.A x q * v (y,z,q)
    simp only [hv, ht.2.2.2, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_sum]
    rw [sum_comm (f := fun h q => b h z * (T.phase y * (T.A x q * T.U y h q)))]
    exact sum_congr rfl fun q _ => sum_congr rfl fun h _ => by ring
  change vectorNormSq (r (T.flip y)) = vectorNormSq (r y)
  rw [h, ← ht.1 (r y)]
  simp only [vectorNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, ht.2.2.1, one_mul]

public theorem chart_pair {cut : (α → ℂ) → α → ℂ} (hc : terminalChart G w s cut)
    {v : α → ℂ} (hv : G *ᵥ v = 0) (f : ℕ → ℝ) :
    reportSum w f (cut v) = reportSum w (fun n => f (s-n)) (cut v) := by
  obtain ⟨o,i,j,t,T,B,ht,hb,hc,hbnd⟩ := hc
  obtain ⟨b,hu⟩ := hbnd v hv
  let r : Fin o × Fin t × Fin i → ℕ := fun p => T.count p.1
  rw [change_coordinates B w r hb hc, change_coordinates B w r hb hc]
  simp only [reportSum, Fintype.sum_prod_type, r]
  rw [← Equiv.sum_comp T.flip (fun y => ∑ z, ∑ x, f (T.count y) * ‖(B *ᵥ cut v) (y,z,x)‖^2)]
  apply sum_congr rfl
  intro y _
  have hsum := ht.2.1 y
  have ht' : T.count (T.flip y) = s - T.count y := by omega
  apply sum_congr rfl
  intro z _
  rw [← mul_sum, ← mul_sum, flip_slice ht hu, ht']

end
end TruthMines.Results.DistributedReadoutBarrier
