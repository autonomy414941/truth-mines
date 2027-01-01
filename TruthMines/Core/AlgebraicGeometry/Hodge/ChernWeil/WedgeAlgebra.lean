module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.DeRhamWedge
public import TruthMines.Core.AlgebraicGeometry.Hodge.CovectorShuffle
import Mathlib.GroupTheory.Perm.Fin

/-!
# Graded identities for the geometric exterior product

The unnormalized alternatization of a multilinear product is the
Mathlib shuffle product of the two alternatizations. Over the reals
every alternating tensor has a normalized multilinear preimage, so
one can prove associativity by checking the ordinary multilinear product.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

open Module
open scoped TensorProduct

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {ι κ ι' : Type*}

private abbrev Raw (ι : Type*) (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  MultilinearMap ℝ (fun _ : ι => E) ℂ

private def rawMul (a : Raw ι E) (b : Raw κ E) : Raw (ι ⊕ κ) E :=
  (LinearMap.mul' ℝ ℂ).compMultilinearMap (a.domCoprod b)

private theorem alt_rawMul [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a : Raw ι E) (b : Raw κ E) :
    (rawMul a b).alternatization =
      (LinearMap.mul' ℝ ℂ).compAlternatingMap (a.alternatization.domCoprod b.alternatization) := by
  rw [rawMul, LinearMap.compMultilinearMap_alternatization, MultilinearMap.domCoprod_alternatization]

private theorem alt_reindex [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (a : Raw ι E) (e : ι ≃ ι') :
    (a.domDomCongr e).alternatization = a.alternatization.domDomCongr e := by
  refine AlternatingMap.ext (fun v => ?_)
  simp only [MultilinearMap.alternatization_apply, AlternatingMap.domDomCongr_apply,
    MultilinearMap.domDomCongr_apply]
  symm
  refine Fintype.sum_equiv (e.permCongr) _ _ (fun sigma => ?_)
  rw [Equiv.Perm.sign_permCongr]
  congr 1
  apply congrArg (fun u : ι → E => a u)
  funext i
  simp

private theorem exists_alternatization_eq [Fintype ι] [DecidableEq ι]
    (a : E [⋀^ι]→ₗ[ℝ] ℂ) : ∃ b : Raw ι E, b.alternatization = a := by
  let r : ℝ := Nat.factorial (Fintype.card ι)
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card ι)
  refine ⟨(r⁻¹ • a).toMultilinearMap, ?_⟩
  rw [AlternatingMap.coe_alternatization, ← Nat.cast_smul_eq_nsmul ℝ]
  change r • (r⁻¹ • a) = a
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

private def rawMulFin {k l : ℕ} (a : Raw (Fin k) E) (b : Raw (Fin l) E) : Raw (Fin (k + l)) E :=
  (rawMul a b).domDomCongr finSumFinEquiv

private theorem rawMulFin_apply {k l : ℕ} (a : Raw (Fin k) E) (b : Raw (Fin l) E)
    (v : Fin (k + l) → E) :
    rawMulFin a b v = a (v ∘ Fin.castAdd l) * b (v ∘ Fin.natAdd k) :=
  rfl

private theorem rawMulFin_assoc {k l m : ℕ} (a : Raw (Fin k) E) (b : Raw (Fin l) E)
    (c : Raw (Fin m) E) :
    (rawMulFin (rawMulFin a b) c).domDomCongr (finCongr (Nat.add_assoc k l m)) =
      rawMulFin a (rawMulFin b c) := by
  refine MultilinearMap.ext (fun v => ?_)
  have ha (i : Fin k) :
      finCongr (Nat.add_assoc k l m) (Fin.castAdd m (Fin.castAdd l i)) =
        Fin.castAdd (l + m) i := Fin.ext rfl
  have hb (i : Fin l) :
      finCongr (Nat.add_assoc k l m) (Fin.castAdd m (Fin.natAdd k i)) =
        Fin.natAdd k (Fin.castAdd m i) := Fin.ext rfl
  have hc (i : Fin m) :
      finCongr (Nat.add_assoc k l m) (Fin.natAdd (k + l) i) =
        Fin.natAdd k (Fin.natAdd l i) := Fin.ext (Nat.add_assoc k l i)
  simp only [MultilinearMap.domDomCongr_apply, rawMulFin_apply, Function.comp_def, ha, hb, hc, mul_assoc]

private def altMulFin {k l : ℕ} (a : E [⋀^Fin k]→ₗ[ℝ] ℂ) (b : E [⋀^Fin l]→ₗ[ℝ] ℂ) :
    E [⋀^Fin (k + l)]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap ((a.domCoprod b).domDomCongr finSumFinEquiv)

private theorem alt_rawMulFin {k l : ℕ} (a : Raw (Fin k) E) (b : Raw (Fin l) E) :
    (rawMulFin a b).alternatization = altMulFin a.alternatization b.alternatization := by
  rw [rawMulFin, alt_reindex, alt_rawMul]
  rfl

private theorem altMulFin_assoc {k l m : ℕ} (a : E [⋀^Fin k]→ₗ[ℝ] ℂ)
    (b : E [⋀^Fin l]→ₗ[ℝ] ℂ) (c : E [⋀^Fin m]→ₗ[ℝ] ℂ) :
    (altMulFin (altMulFin a b) c).domDomCongr (finCongr (Nat.add_assoc k l m)) =
      altMulFin a (altMulFin b c) := by
  obtain ⟨A, rfl⟩ := exists_alternatization_eq a
  obtain ⟨B, rfl⟩ := exists_alternatization_eq b
  obtain ⟨C, rfl⟩ := exists_alternatization_eq c
  simp_rw [← alt_rawMulFin, ← alt_reindex, rawMulFin_assoc]

private def blockPerm (k l : ℕ) : Equiv.Perm (Fin (k + l)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin k) (Fin l))).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm l k)))

private theorem blockPerm_left {k l : ℕ} (i : Fin k) :
    blockPerm k l (Fin.castAdd l i) = finCongr (Nat.add_comm l k) (Fin.natAdd l i) := by
  rw [← finSumFinEquiv_apply_left]
  simp [blockPerm]

private theorem blockPerm_right {k l : ℕ} (i : Fin l) :
    blockPerm k l (Fin.natAdd k i) = finCongr (Nat.add_comm l k) (Fin.castAdd k i) := by
  rw [← finSumFinEquiv_apply_right]
  simp [blockPerm]

private theorem rotate_pow_val {n : ℕ} (i : Fin n) (j : ℕ) :
    (((finRotate n) ^ j) i : ℕ) = (i.val + j) % n := by
  have := i.neZero
  induction j with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    change ((i.val + j) % n + 1 % n) % n = (i.val + (j + 1)) % n
    rw [← Nat.add_mod, Nat.add_assoc]

private theorem blockPerm_eq_rotate_pow (k l : ℕ) :
    blockPerm k l = (finRotate (k + l)) ^ l := by
  apply Equiv.ext
  intro i
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
  cases u with
  | inl i =>
    rw [finSumFinEquiv_apply_left, blockPerm_left]
    apply Fin.ext
    rw [rotate_pow_val]
    change l + i.val = (i.val + l) % (k + l)
    rw [Nat.mod_eq_of_lt (Nat.add_lt_add_right i.isLt l), Nat.add_comm]
  | inr i =>
    rw [finSumFinEquiv_apply_right, blockPerm_right]
    apply Fin.ext
    rw [rotate_pow_val]
    change i.val = (k + i.val + l) % (k + l)
    rw [show k + i.val + l = i.val + (k + l) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val < k + l by omega)]

private theorem blockPerm_sign (k l : ℕ) :
    Equiv.Perm.sign (blockPerm k l) = (-1) ^ (k * l) := by
  rw [blockPerm_eq_rotate_pow, map_pow, sign_finRotate, ← pow_mul]
  cases l with
  | zero => simp
  | succ l =>
    have h : (-1 : ℤˣ) ^ (l * (l + 1)) = 1 := by
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self l
      rw [ht, ← two_mul, pow_mul]
      simp [show (-1 : ℤˣ) ^ 2 = 1 by decide]
    rw [show k + (l + 1) - 1 = k + l by omega, Nat.add_mul, pow_add, h, mul_one]

private theorem rawMulFin_swap {k l : ℕ} (a : Raw (Fin k) E) (b : Raw (Fin l) E) :
    (rawMulFin b a).domDomCongr (finCongr (Nat.add_comm l k)) =
      (rawMulFin a b).domDomCongr (blockPerm k l) := by
  refine MultilinearMap.ext (fun v => ?_)
  simp only [MultilinearMap.domDomCongr_apply, rawMulFin_apply, Function.comp_def,
    blockPerm_left, blockPerm_right, mul_comm]

private theorem altMulFin_swap {k l : ℕ} (a : E [⋀^Fin k]→ₗ[ℝ] ℂ)
    (b : E [⋀^Fin l]→ₗ[ℝ] ℂ) :
    (altMulFin b a).domDomCongr (finCongr (Nat.add_comm l k)) =
      ((-1 : ℝ) ^ (k * l)) • altMulFin a b := by
  obtain ⟨A, rfl⟩ := exists_alternatization_eq a
  obtain ⟨B, rfl⟩ := exists_alternatization_eq b
  rw [← alt_rawMulFin, ← alt_reindex, rawMulFin_swap, alt_reindex, AlternatingMap.domDomCongr_perm,
    blockPerm_sign, alt_rawMulFin, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  norm_num

section

variable [TopologicalSpace E]

/-- Associativity of the covector wedge, with the canonical reassociation of slots. -/
public theorem wedgeCovector_assoc_eval {k l m : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ)
    (b : E [⋀^Fin l]→L[ℝ] ℂ) (c : E [⋀^Fin m]→L[ℝ] ℂ) (v : Fin (k + (l + m)) → E) :
    wedgeCovector (wedgeCovector a b) c (v ∘ finCongr (Nat.add_assoc k l m)) =
      wedgeCovector a (wedgeCovector b c) v :=
  DFunLike.congr_fun (altMulFin_assoc a.toAlternatingMap b.toAlternatingMap c.toAlternatingMap) v

/-- Graded commutativity of the covector wedge, with the canonical slot cast. -/
public theorem wedgeCovector_swap_eval {k l : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℂ)
    (b : E [⋀^Fin l]→L[ℝ] ℂ) (v : Fin (k + l) → E) :
    wedgeCovector b a (v ∘ finCongr (Nat.add_comm l k)) =
      ((-1 : ℝ) ^ (k * l)) • wedgeCovector a b v :=
  DFunLike.congr_fun (altMulFin_swap a.toAlternatingMap b.toAlternatingMap) v

end

end

section OneCovector

open Equiv Set Function

noncomputable section

private def oneTailEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))

private theorem oneTailEquiv_left {k : ℕ} (i : Fin 1) :
    oneTailEquiv k (Sum.inl i) = 0 := by
  rw [Subsingleton.elim i 0]
  rfl

private theorem oneTailEquiv_right {k : ℕ} (i : Fin k) :
    oneTailEquiv k (Sum.inr i) = i.succ := by
  apply Fin.ext
  simp [oneTailEquiv]

private def oneShuffle {k : ℕ} (i : Fin (k + 1)) : Perm (Fin 1 ⊕ Fin k) :=
  (oneTailEquiv k).symm.permCongr i.cycleRange.symm

private theorem oneShuffle_left {k : ℕ} (i : Fin (k + 1)) (j : Fin 1) :
    oneTailEquiv k (oneShuffle i (Sum.inl j)) = i := by
  simp [oneShuffle, Equiv.permCongr_apply, oneTailEquiv_left, Fin.cycleRange_symm_zero]

private theorem oneShuffle_right {k : ℕ} (i : Fin (k + 1)) (j : Fin k) :
    oneTailEquiv k (oneShuffle i (Sum.inr j)) = i.succAbove j := by
  simp [oneShuffle, Equiv.permCongr_apply, oneTailEquiv_right, Fin.cycleRange_symm_succ]

private theorem oneShuffle_sign {k : ℕ} (i : Fin (k + 1)) :
    (oneShuffle i).sign = (-1 : ℤˣ) ^ i.val := by
  rw [oneShuffle, Perm.sign_permCongr]
  change Perm.sign ((Fin.cycleRange i)⁻¹) = _
  rw [Perm.sign_inv, Fin.sign_cycleRange]

private def oneSlots (k : ℕ) : Fin (k + 1) ≃ powersetCard (Fin (1 + k)) 1 :=
  Equiv.ofBijective (fun i => ⟨{(finCongr (Nat.add_comm 1 k)).symm i}, by simp⟩) (by
    constructor
    · intro i j h
      have h' : ({(finCongr (Nat.add_comm 1 k)).symm i} : Finset _) =
          {(finCongr (Nat.add_comm 1 k)).symm j} := congrArg Subtype.val h
      simpa using h'
    · intro s
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp s.property
      refine ⟨finCongr (Nat.add_comm 1 k) j, Subtype.ext ?_⟩
      simpa using hj.symm)

private def oneShuffleEquiv (k : ℕ) : Fin (k + 1) ≃ Perm.ModSumCongr (Fin 1) (Fin k) :=
  (oneSlots k).trans shuffleEquiv.symm

private theorem oneShuffleEquiv_apply {k : ℕ} (i : Fin (k + 1)) :
    oneShuffleEquiv k i = Quotient.mk'' (oneShuffle i) := by
  apply shuffleEquiv.injective
  rw [oneShuffleEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply Subtype.ext
  ext z
  rw [mem_shuffleEquiv_mk]
  change z ∈ ({(finCongr (Nat.add_comm 1 k)).symm i} : Finset _) ↔ _
  rw [Finset.mem_singleton, Equiv.eq_symm_apply]
  constructor
  · intro hz
    refine ⟨0, (finCongr (Nat.add_comm 1 k)).injective ?_⟩
    change oneTailEquiv k (oneShuffle i (Sum.inl 0)) = _
    rw [oneShuffle_left, hz]
  · rintro ⟨j, rfl⟩
    exact oneShuffle_left i j

/-- The first-slot expansion of the exterior product with a one-covector. -/
public theorem wedgeCovector_one_eval
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (a : E [⋀^Fin 1]→L[ℝ] ℂ) (b : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 1) → E) :
    wedgeCovector a b (v ∘ finCongr (Nat.add_comm 1 k)) =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * (a (fun _ => v i) * b (v ∘ i.succAbove)) := by
  classical
  change wedgeAlt a b (v ∘ finCongr (Nat.add_comm 1 k)) = _
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  refine (Equiv.sum_comp (oneShuffleEquiv k) _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [oneShuffleEquiv_apply, AlternatingMap.domCoprod.summand_mk'']
  simp only [smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, map_zsmul_unit, LinearMap.mul'_apply,
    Function.comp_def]
  change (oneShuffle i).sign •
    (a (fun j => v (oneTailEquiv k (oneShuffle i (Sum.inl j)))) *
      b (fun j => v (oneTailEquiv k (oneShuffle i (Sum.inr j))))) = _
  simp only [oneShuffle_left, oneShuffle_right, oneShuffle_sign, Units.smul_def,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

end

end OneCovector

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Transport of an exterior degree acts by the canonical reindexing of slots. -/
public theorem SmoothForm.cast_field_apply {n p : ℕ} (h : n = p) (alpha : SmoothForm E M n)
    (x : M) (v : Fin p → TangentSpace 𝓘(ℝ, E) x) :
    (cast (congrArg (SmoothForm E M) h) alpha).field x v =
      alpha.field x (v ∘ finCongr h) := by
  cases h
  rfl

/-- Associativity of the exterior product on genuine smooth forms. -/
public theorem SmoothForm.wedge_assoc {k l m : ℕ} (alpha : SmoothForm E M k)
    (beta : SmoothForm E M l) (gamma : SmoothForm E M m) :
    cast (congrArg (SmoothForm E M) (Nat.add_assoc k l m)) ((alpha.wedge beta).wedge gamma) =
      alpha.wedge (beta.wedge gamma) := by
  apply SmoothForm.ext
  funext x
  refine ContinuousAlternatingMap.ext (fun v => ?_)
  rw [SmoothForm.cast_field_apply]
  exact TorusHodgeRiemann.wedgeCovector_assoc_eval (alpha.field x) (beta.field x) (gamma.field x) v

/-- Graded commutativity of the exterior product on genuine smooth forms. -/
public theorem SmoothForm.wedge_swap {k l : ℕ} (alpha : SmoothForm E M k)
    (beta : SmoothForm E M l) :
    cast (congrArg (SmoothForm E M) (Nat.add_comm l k)) (beta.wedge alpha) =
      ((-1 : ℝ) ^ (k * l)) • alpha.wedge beta := by
  apply SmoothForm.ext
  funext x
  refine ContinuousAlternatingMap.ext (fun v => ?_)
  rw [SmoothForm.cast_field_apply]
  exact TorusHodgeRiemann.wedgeCovector_swap_eval (alpha.field x) (beta.field x) v

end TruthMines.Core.AlgebraicGeometry.Hodge
