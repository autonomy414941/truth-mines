module

public import TruthMines.OddTrace.Stages
public import TruthMines.OddTrace.Incidence

/-!
# The two new coordinates generate the common quadratic extension

Both coordinates of the image can be recovered from the lift over
the source field. Conversely the abscissas recover the lift without
adjoining either of the two square roots again.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Branch

open IntermediateField Cover

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
  {x y X Y r σ τ z : L}

theorem generated (A : ∀ E : IntermediateField k L,
    x ∈ E ∧ y ∈ E ∧ r ∈ E ∧ σ ∈ E ∧ τ ∈ E)
    (hr : r ≠ 0) (hne : r ≠ r⁻¹) (hs : z+σ ≠ 0)
    (hz : root r x X = z) (hy : r^3*Y*(z+σ) = y*(r*z+τ)) [CharZero L] :
    k⟮X,Y⟯ = k⟮2*z-x⟯ := by
  apply le_antisymm
  · let E := k⟮2*z-x⟯
    obtain ⟨mx,my,mr,ms,mt⟩ := A E
    have mz : z ∈ E := by
      have h : (2*z-x+x)/2 = z := by field_simp; ring
      rw [← h]
      exact div_mem (add_mem (mem_adjoin_simple_self _ _) mx) (ofNat_mem _ 2)
    have mX : X ∈ E := by
      have h : X = z*(r-r⁻¹)+r⁻¹*x := by
        apply sub_eq_iff_eq_add.mp
        exact (div_eq_iff (sub_ne_zero.mpr hne)).mp hz
      rw [h]
      exact add_mem (mul_mem mz (sub_mem mr (inv_mem mr))) (mul_mem (inv_mem mr) mx)
    have mY : Y ∈ E := by
      have h : Y = y*(r*z+τ)/(r^3*(z+σ)) := by
        apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hr) hs)).mpr
        rw [← hy]
        ring
      rw [h]
      exact div_mem (mul_mem my (add_mem (mul_mem mr mz) mt))
        (mul_mem (pow_mem mr _) (add_mem mz ms))
    rw [adjoin_le_iff,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨mX,mY⟩
  · let E := k⟮X,Y⟯
    obtain ⟨mx,_,mr,_⟩ := A E
    have mX : X ∈ E := subset_adjoin k _ (Set.mem_insert _ _)
    have mz : z ∈ E := by
      rw [← hz,root]
      exact div_mem (sub_mem mX (mul_mem (inv_mem mr) mx))
        (sub_mem mr (inv_mem mr))
    rw [adjoin_simple_le_iff]
    exact sub_mem (mul_mem (ofNat_mem _ 2) mz) mx

theorem tower_mem (x y : L) (E : IntermediateField k⟮x⟯⟮y⟯ L) :
    x ∈ E ∧ y ∈ E ∧ ∀ a : k, algebraMap k L a ∈ E := by
  have lift : ∀ t : L, t ∈ k⟮x⟯ → t ∈ E := by
    intro t ht
    exact E.algebraMap_mem ⟨t,IntermediateField.algebraMap_mem k⟮x⟯⟮y⟯ ⟨t,ht⟩⟩
  exact ⟨lift x (mem_adjoin_simple_self k x),
    E.algebraMap_mem ⟨y,mem_adjoin_simple_self _ y⟩,
    fun a => lift _ (IntermediateField.algebraMap_mem _ a)⟩

end Branch

end Twist

end

end TruthMines.OddTrace
