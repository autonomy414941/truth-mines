module

public import TruthMines.HodgeChernLifting.Adic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Quotient

/-!
# Finiteness of an isolated branch

For a complete local base with finite residue field extension, an
isolated closed fibre upgrades dominance to a finite cover. There is
no flatness assumption and the source need not be of finite type.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {B A : Type*} [CommRing B] [CommRing A]

private theorem precomplete_fin (I : Ideal B) [IsPrecomplete I B] (n : ℕ) :
    IsPrecomplete I (Fin n → B) where
  prec' x hx := by
    have hcoord (i : Fin n) {j k : ℕ} (h : j ≤ k) :
        x j i ≡ x k i [SMOD thick B (I^j)] :=
      SModEq.sub_mem.mpr (thick_map (LinearMap.proj i) (SModEq.sub_mem.mp (hx h)))
    choose y hy using fun i => IsPrecomplete.prec' (I := I) (fun k => x k i) (@hcoord i)
    refine ⟨y, fun k => SModEq.sub_mem.mpr ?_⟩
    have he : x k - y = ∑ i : Fin n, Pi.single i (x k i - y i) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact thick_map (LinearMap.single B (fun _ : Fin n => B) i)
      (SModEq.sub_mem.mp (hy i k))

/-- Topological generation from the closed fibre. -/
private theorem finite_of_fibre (I : Ideal B) [IsPrecomplete I B]
    [Algebra B A] [IsHausdorff I A] [Module.Finite B (A ⧸ I.map (algebraMap B A))] :
    Module.Finite B A := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' B (A ⧸ I.map (algebraMap B A))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Ideal.Quotient.mkₐ B (I.map (algebraMap B A))).toLinearMap f
    (Ideal.Quotient.mkₐ_surjective B _)
  let _ := precomplete_fin I n
  refine Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective (I := I) ?_)
  rw [Ideal.smul_top_eq_map]
  rw [← hg] at hf
  exact hf

variable [Algebra B A] [IsNoetherianRing A] [IsLocalRing A]
variable [Module.Finite B (A ⧸ maximalIdeal A)]

private theorem finite_thickening {J : Ideal A} (hJ : J.radical = maximalIdeal A) :
    Module.Finite B (A ⧸ J) := by
  have hle : J ≤ maximalIdeal A := Ideal.le_radical.trans_eq hJ
  refine Module.finite_of_surjective_of_ker_le_nilradical
    (Ideal.Quotient.factorₐ B hle) (Ideal.Quotient.factor_surjective hle) ?_
    (IsNoetherian.noetherian _)
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : x ∈ J.radical := by
    rw [hJ, ← Ideal.Quotient.eq_zero_iff_mem]
    exact hy
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  exact show IsNilpotent _ from ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

variable [IsLocalRing B] [IsPrecomplete (maximalIdeal B) B]

theorem finite_branch {P : Ideal A} [P.IsPrime]
    (hiso : (P ⊔ (maximalIdeal B).map (algebraMap B A)).radical = maximalIdeal A) :
    Module.Finite B (A ⧸ P) := by
  let I := maximalIdeal B
  let J := I.map (algebraMap B A)
  have hJ : J ≤ maximalIdeal A := le_sup_right.trans (Ideal.le_radical.trans_eq hiso)
  have hm : I.map (algebraMap B (A ⧸ P)) = J.map (Ideal.Quotient.mkₐ B P) := by
    change _ = (I.map (algebraMap B A)).map (Ideal.Quotient.mk P)
    rw [Ideal.map_map]
    rfl
  have hfin : Module.Finite B ((A ⧸ P) ⧸ I.map (algebraMap B (A ⧸ P))) := by
    rw [hm]
    have h := finite_thickening (B := B) hiso
    let e := DoubleQuot.quotQuotEquivQuotSupₐ B P J
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hhaus : IsHausdorff I (A ⧸ P) := by
    apply IsHausdorff.map_algebraMap_iff (S := A) |>.mp
    exact IsHausdorff.of_le_jacobson _ _ (hJ.trans (maximalIdeal_le_jacobson _))
  exact finite_of_fibre I

end TruthMines.HodgeChernLifting
