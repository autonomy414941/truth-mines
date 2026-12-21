import TruthMines.AlternatingRank.Tree
import TruthMines.AlternatingRank.Polar

/-! Ordinary binary query nodes. A batch is traversed one bit at a time. -/

open Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type}

/-- Read the listed forms, then use the answers to choose a continuation. -/
def askList : (r : ℕ) → (Fin r → Bits ι →ₗ[Bit] Bit) → (Bits (Fin r) → AlternatingRank.Tree ι) → AlternatingRank.Tree ι
  | 0, _, k => k 0
  | r+1, Q, k => .ask (Q 0) fun b =>
    askList r (fun i => Q i.succ) (fun u => k (Matrix.vecCons b u))

theorem askList_spec (r d : ℕ) (Q : Fin r → Bits ι →ₗ[Bit] Bit) (k : Bits (Fin r) → AlternatingRank.Tree ι)
    (h : ∀ a, (k a).depth ≤ d) :
    (askList r Q k).depth ≤ r+d ∧
    ∀ x, (askList r Q k).run x = (k (fun i => Q i x)).run x := by
  induction r with
  | zero =>
    rw [askList,zero_add]
    exact ⟨h _,fun x => congrArg (fun a => (k a).run x) (Subsingleton.elim _ _)⟩
  | succ r ih =>
    have he (b : Bit) := ih (fun i => Q i.succ) (fun u => k (Matrix.vecCons b u)) (fun _ => h _)
    rw [askList,AlternatingRank.Tree.depth,Nat.succ_add]
    refine ⟨Nat.succ_le_succ (max_le (he 0).1 (he 1).1),?_⟩
    intro x
    rw [AlternatingRank.Tree.run,(he (Q 0 x)).2]
    have hq : Matrix.vecCons (Q 0 x) (fun i : Fin r => Q i.succ x) =
        fun i => Q i x := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hq]

variable [Fintype ι]

def askCosets (U : Submodule Bit (Bits ι))
    (k : (Bits ι →ₗ[Bit] Bits ι) → Bits ι → AlternatingRank.Tree ι) : AlternatingRank.Tree ι :=
  let W := U.exists_isCompl.choose
  let hw : IsCompl U W := U.exists_isCompl.choose_spec
  let e := (finBasis Bit W).equivFun
  let L := e.toLinearMap.comp (W.projectionOnto U hw.symm)
  askList (finrank Bit W) (fun i => (LinearMap.proj i).comp L)
    (fun a => k (U.projection W hw) (e.symm a).val)

theorem askCosets_spec (f : Bits ι → Bit) (U : Submodule Bit (Bits ι))
    (k : (Bits ι →ₗ[Bit] Bits ι) → Bits ι → AlternatingRank.Tree ι)
    (r d : ℕ) (hr : Fintype.card ι ≤ finrank Bit U + r)
    (hk : ∀ P : Bits ι →ₗ[Bit] Bits ι, (∀ x, P x ∈ U) →
      ∀ a, (k P a).depth ≤ d ∧ ∀ x, (k P a).run x = f (P x + a)) :
    (askCosets U k).depth ≤ r+d ∧ ∀ x, (askCosets U k).run x = f x := by
  let W := U.exists_isCompl.choose
  have hw : IsCompl U W := U.exists_isCompl.choose_spec
  let P := U.projection W hw
  let e := (finBasis Bit W).equivFun
  let L := e.toLinearMap.comp (W.projectionOnto U hw.symm)
  let Q : Fin (finrank Bit W) → Bits ι →ₗ[Bit] Bit :=
    fun i => (LinearMap.proj i).comp L
  have h := hk P (Submodule.projection_apply_mem hw)
  obtain ⟨hd,hx⟩ := askList_spec _ d Q (fun a => k P (e.symm a).val) fun _ => (h _).1
  have hw' := Submodule.finrank_add_eq_of_isCompl hw
  rw [Module.finrank_pi] at hw'
  refine ⟨hd.trans (by omega),fun x => (hx x).trans (((h _).2 x).trans ?_)⟩
  change f (P x + (e.symm (e (W.projectionOnto U hw.symm x))).val) = _
  rw [e.symm_apply_apply,Submodule.coe_projectionOnto_apply,
    Submodule.projection_add_projection_eq_self]

/-- Reading an entire input is useful at high degree. -/
def allBits (f : Bits ι → Bit) : AlternatingRank.Tree ι :=
  let e := (finBasis Bit (Bits ι)).equivFun
  askList _ (fun i => (LinearMap.proj i).comp e.toLinearMap)
    (fun a => .leaf (f (e.symm a)))

theorem allBits_spec (f : Bits ι → Bit) :
    (allBits f).depth ≤ Fintype.card ι ∧ ∀ x, (allBits f).run x = f x := by
  let e := (finBasis Bit (Bits ι)).equivFun
  obtain ⟨hd,hx⟩ := askList_spec _ 0 (fun i => (LinearMap.proj i).comp e.toLinearMap)
    (fun a => .leaf (f (e.symm a))) (fun _ => le_rfl)
  refine ⟨hd.trans (by simp),fun x => (hx x).trans ?_⟩
  exact congrArg f (e.symm_apply_apply x)

variable [DecidableEq ι]

def finish (f : Bits ι → Bit) : AlternatingRank.Tree ι :=
  let q : Bits ι →ₗ[Bit] Bit := ∑ i, (f (Pi.single i 1) + f 0) • LinearMap.proj i
  .ask q (fun a => .leaf (a + f 0))

theorem finish_spec (f : Bits ι → Bit) (h : Degree f 1) :
    (finish f).depth ≤ 1 ∧ ∀ x, (finish f).run x = f x := by
  refine ⟨le_rfl,fun x => ?_⟩
  have he := congrFun (affine_deriv h x) 0
  rw [finish,AlternatingRank.Tree.run,AlternatingRank.Tree.run,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  simp only [deriv,delta,zero_add] at he
  rw [Finset.sum_congr rfl (fun i _ => mul_comm _ (x i)),he,CharTwo.add_cancel_right]

end

end TruthMines.ParityPolicy
