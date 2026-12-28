/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.CommonRank
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Leading-coordinate subspaces for an ordered basis of the scalar
extension. We keep all layers simultaneously and have an exact sum
of the codimensions, rather than selecting one layer independently
for each form. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Leading

open Finset Module Core.Algebra.SliceRank
open scoped Classical

noncomputable section

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Fintype I] {N : ℕ}

abbrev Blocks (K I : Type) (N : ℕ) := Fin N→ I→ K

def blockLayer (H : Submodule K (Blocks K I N)) (j : ℕ) :
    Submodule K (Blocks K I N) where
  carrier := {x | x∈H ∧ ∀ i : Fin N, j≤ i.val → x i=0}
  zero_mem' := ⟨H.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨H.add_mem ha hb,fun i hi => by simp [ha' i hi,hb' i hi]⟩
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    exact ⟨H.smul_mem c ha,fun i hi => by simp [ha' i hi]⟩

def topMap (H : Submodule K (Blocks K I N)) (j : Fin N) :
    blockLayer H (j.val+1) →ₗ[K] (I→ K) :=
  (LinearMap.proj j).comp (blockLayer H (j.val+1)).subtype

def lead (H : Submodule K (Blocks K I N)) (j : Fin N) : Submodule K (I→ K) :=
  LinearMap.range (topMap H j)

theorem lead_lift (H : Submodule K (Blocks K I N)) (j : Fin N) {x : I→ K}
    (hx : x∈lead H j) :
    ∃ p∈H, p j=x ∧ ∀ t : Fin N, j<t → p t=0 := by
  obtain ⟨p,hp⟩ := hx
  exact ⟨p.val,p.prop.1,hp,fun t ht => p.prop.2 t (by exact ht)⟩

private theorem rank_jump (H : Submodule K (Blocks K I N)) (j : Fin N) :
    finrank K (blockLayer H (j.val+1)) =
      finrank K (blockLayer H j.val)+finrank K (lead H j) := by
  let f := topMap H j
  let P := (blockLayer H (j.val+1)).subtype.comp (LinearMap.ker f).subtype
  have hP : Function.Injective P := Subtype.val_injective.comp Subtype.val_injective
  have he : LinearMap.range P=blockLayer H j.val := by
    ext x
    constructor
    · rintro ⟨⟨⟨x,hx,hr⟩,h⟩,rfl⟩
      refine ⟨hx,?_⟩
      intro i hi
      by_cases he : i=j
      · subst i
        exact LinearMap.mem_ker.mp h
      · exact hr i (by change j.val≤ i.val at hi; omega)
    · intro hx
      let y : blockLayer H (j.val+1) := ⟨x,hx.1,fun i hi => hx.2 i (by omega)⟩
      have hy : y ∈ LinearMap.ker f := LinearMap.mem_ker.mpr (hx.2 j le_rfl)
      exact ⟨⟨y,hy⟩,rfl⟩
  have hdim : finrank K (LinearMap.ker f)=finrank K (blockLayer H j.val) := by
    rw [← he,LinearMap.finrank_range_of_inj hP]
  have h := f.finrank_range_add_finrank_ker
  rw [hdim] at h
  exact h.symm.trans (add_comm _ _)

theorem lead_rank_sum (H : Submodule K (Blocks K I N)) :
    (∑ j, finrank K (lead H j))=finrank K H := by
  classical
  let h (j : ℕ) := if hj : j<N then finrank K (lead H ⟨j,hj⟩) else 0
  have hbase : blockLayer H 0 = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact funext fun i => hx.2 i (Nat.zero_le _)
  have ht (n : ℕ) (hn : n≤ N) : (∑ j∈range n,h j)=finrank K (blockLayer H n) := by
    induction n with
    | zero => rw [sum_range_zero,hbase,finrank_bot]
    | succ n ih =>
      rw [sum_range_succ,ih (by omega)]
      have hj : n<N := by omega
      simp only [h,dif_pos hj]
      exact (rank_jump H ⟨n,hj⟩).symm
  have htop : blockLayer H N=H := by
    ext x
    refine ⟨fun hx => hx.1,fun hx => ⟨hx,fun i hi => ?_⟩⟩
    exact False.elim (Nat.not_le_of_lt i.isLt hi)
  calc
    (∑ j,finrank K (lead H j))=∑ n∈range N,h n := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun j _ => by simp [h,j.isLt]
    _ = finrank K (blockLayer H N) := ht N le_rfl
    _ = finrank K H := by rw [htop]

def blocksEquiv (b : Basis (Fin N) K L) : (I→ L) ≃ₗ[K] Blocks K I N where
  toFun x j i := b.equivFun (x i) j
  invFun x i := b.equivFun.symm (fun j => x j i)
  left_inv x := by funext i; simp
  right_inv x := by
    funext j i
    exact congrFun (b.equivFun.apply_symm_apply (fun a => x a i)) j
  map_add' x y := by funext j i; simp
  map_smul' a x := by funext j i; simp

def allBlocks (b : Basis (Fin N) K L) (U : Submodule L (I→ L)) :
    Submodule K (Blocks K I N) :=
  (U.restrictScalars K).map (blocksEquiv b).toLinearMap

def leading (b : Basis (Fin N) K L) (U : Submodule L (I→ L)) (j : Fin N) :
    Submodule K (I→ K) :=
  lead (allBlocks b U) j

def codim {F : Type} [Field F] (U : Submodule F (I→ F)) : ℕ :=
  Fintype.card I-finrank F U

theorem codim_sum (b : Basis (Fin N) K L) (U : Submodule L (I→ L)) :
    (∑ j, codim (leading b U j))=N*codim U := by
  letI : FiniteDimensional K L := b.finiteDimensional_of_finite
  have hdim : finrank K L=N := by rw [finrank_eq_card_basis b,Fintype.card_fin]
  have hU : finrank K (allBlocks b U)=N*finrank L U := by
    rw [allBlocks,LinearEquiv.finrank_map_eq]
    change finrank K U=N*finrank L U
    rw [← hdim]
    exact (Module.finrank_mul_finrank K L U).symm
  unfold codim
  rw [sum_tsub_distrib _ (fun j _ => by
    simpa [finrank_pi] using (leading b U j).finrank_le)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (∑ j,finrank K (leading b U j)) = finrank K (allBlocks b U) from
    lead_rank_sum (allBlocks b U),hU]
  exact (Nat.mul_sub_left_distrib _ _ _).symm

/-- A ground-field leading vector has an actual lift, with zero
coefficients in strictly higher positions. -/
theorem leading_lift (b : Basis (Fin N) K L) (U : Submodule L (I→ L)) (j : Fin N)
    {x : I→ K} (hx : x∈leading b U j) :
    ∃ v∈U, (∀ i,b.equivFun (v i) j=x i) ∧
      ∀ t : Fin N, j<t → ∀ i,b.equivFun (v i) t=0 := by
  obtain ⟨a,ha,haj,hat⟩ := lead_lift (allBlocks b U) j hx
  obtain ⟨v,hv,rfl⟩ := ha
  have h₁ : ∀ i,b.equivFun (v i) j=x i := fun i => congrFun haj i
  refine ⟨v,hv,h₁,fun t ht i => ?_⟩
  exact congrFun (hat t ht) i

variable {d : ℕ} [NeZero d]

/-- A simultaneous common box is preserved under leading-layer
selection whenever the top basis product has the asserted coefficient
and all strictly lower products have zero coefficient there. -/
theorem leading_vanishing (b : Basis (Fin N) K L)
    (T : (Fin d→ I)→ K) (U : Box (Fin d) I L)
    (hU : Vanishes (change L T) U) (k : Fin d→ Fin N) (top : Fin N)
    (hprod : ∀ t : Fin d→ Fin N, (∀ i,t i≤ k i) →
      b.equivFun (∏ i,b (t i)) top=(if t=k then 1 else 0)) :
    Vanishes T (fun i => leading b (U i) (k i)) := by
  classical
  intro x hx
  choose v hv hlead hlower using fun i => leading_lift b (U i) (k i) (hx i)
  let c (i : Fin d) (j : I) (t : Fin N) := b.equivFun (v i j) t
  have hexpand (i : Fin d) (j : I) : v i j=∑ t, c i j t • b t := by
    rw [← Basis.equivFun_symm_apply]
    exact (b.equivFun.symm_apply_apply _).symm
  let f : L →ₗ[K] K := (LinearMap.proj top).comp b.equivFun.toLinearMap
  have hz := congrArg f (hU v hv)
  rw [map_zero] at hz
  change f (form (change L T) v)=0 at hz
  have he : f (form (change L T) v)=form T x := by
    unfold form
    simp only [change,hexpand,Fintype.prod_sum,mul_sum,map_sum]
    apply sum_congr rfl
    intro j _
    have hterm (t : Fin d→ Fin N) :
        f (algebraMap K L (T j) * ∏ i, c i (j i) (t i) • b (t i)) =
          (T j * ∏ i,c i (j i) (t i)) * f (∏ i,b (t i)) := by
      simp only [Algebra.smul_def,prod_mul_distrib,← map_prod,← map_mul]
      rw [← Algebra.smul_def,map_smul,smul_eq_mul]
      rw [← Algebra.smul_def,map_smul,smul_eq_mul]
      ring
    simp only [hterm]
    rw [sum_eq_single k]
    · rw [show f (∏ i,b (k i))=1 from by simpa [f] using hprod k (fun _ => le_rfl)]
      have hec : (∏ i,c i (j i) (k i))=∏ i,x i (j i) :=
        prod_congr rfl (fun i _ => hlead i (j i))
      rw [hec,mul_one]
    · intro t _ htk
      by_cases ht : ∀ i,t i≤ k i
      · rw [show f (∏ i,b (t i))=0 from by simpa [f,htk] using hprod t ht,mul_zero]
      · push_neg at ht
        obtain ⟨i,hi⟩ := ht
        have hc : c i (j i) (t i)=0 := hlower i (t i) hi _
        rw [prod_eq_zero (mem_univ i) hc,mul_zero,zero_mul]
    · simp
  exact he.symm.trans hz

end
end TruthMines.Results.SharpInseparableSlice.Leading
