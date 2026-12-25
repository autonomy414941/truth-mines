module

public import TruthMines.Results.StrictStability.Wires
public import TruthMines.Results.StrictStability.Stability

/-!
The switching alphabet has one matrix per packet. The state consists of
a cyclic counter, the one-bit controller state, and the tensor of wire
states. From any state only a single next control block is possible.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix
open scoped Classical

abbrev Counter (M : ℕ) := Fin (2^M) × Bool
abbrev Index (M : ℕ) (I U : Type) := Counter M × (I → U)

def tick (M r : ℕ) : Fin (2^M) :=
  ⟨r % 2^M,Nat.mod_lt _ (by positivity)⟩

@[simp] theorem tick_val (M r : ℕ) : (tick M r).val = r % 2^M := rfl
@[simp] theorem tick_fin {M : ℕ} (a : Fin (2^M)) : tick M a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem tick_step (M r : ℕ) : tick M ((tick M r).val+1) = tick M (r+1) := by
  apply Fin.ext
  exact (Nat.mod_modEq _ _).add_right 1

variable {E I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable (D : Device E I) (A : ClockMatrix U) (M : ℕ)

def switches (p : Packet D) : Matrix (Index M I U) (Index M I U) ℚ :=
  Matrix.of fun z z' =>
    if admissibleEdge D M z.1.1.val z.1.2 p.1 then
      if z'.1 = (tick M (z.1.1.val+1),D.dst p.1) then payload D A p z.2 z'.2 else 0
    else 0

omit [DecidableEq I] in
theorem row_step (hm : 0 < M) (p : Packet D) (r : ℕ) (d : Bool)
    (x : I → U) (z : Index M I U) :
    switches D A M p ((tick M r,d),x) z =
    if admissibleEdge D M r d p.1 then
      if z.1 = (tick M (r+1),D.dst p.1) then payload D A p x z.2 else 0
    else 0 := by
  have hh : (tick M r).val ≡ r [MOD 2^M] := Nat.mod_modEq _ _
  simp only [switches,Matrix.of_apply,test_mod D hm hh,tick_step]

theorem routed (hm : 0 < M) (w : List (Packet D)) (r : ℕ) (d : Bool)
    (x : I → U) (q : Counter M) (y : I → U) :
    wordProd (switches D A M) w ((tick M r,d),x) (q,y) =
      if Walk D M r d w then
        if q = (tick M (r+w.length),finish D d w) then wordProd (payload D A) w x y else 0
      else 0 := by
  induction w generalizing r d x with
  | nil =>
    simp only [wordProd_nil,List.length_nil,Nat.add_zero,Walk,finish,Matrix.one_apply,
      Prod.mk.injEq]
    obtain ⟨t,b⟩ := q
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  | cons p w ih =>
    rw [wordProd_cons,Matrix.mul_apply,Fintype.sum_prod_type,Walk]
    simp only [row_step D A M hm]
    by_cases he : admissibleEdge D M r d p.1
    · simp only [ite_eq_left he,ite_mul,zero_mul,Finset.sum_ite_irrel,
        Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      simp only [ih,finish,List.length_cons,show r+1+w.length = r+(w.length+1) by omega]
      simp only [wordProd_cons,Matrix.mul_apply]
      split_ifs <;> simp_all
    · simp [he]

theorem entry_of_walk (hm : 0 < M) (w : List (Packet D)) (r : ℕ) (d : Bool)
    (h : Walk D M r d w) (x y : I → U) :
    ∃ i j, wordProd (switches D A M) w i j = wordProd (payload D A) w x y := by
  refine ⟨((tick M r,d),x),((tick M (r+w.length),finish D d w),y),?_⟩
  rw [routed D A M hm,ite_eq_left h,ite_eq_left rfl]

theorem walk_of_entry (hm : 0 < M) (w : List (Packet D)) (i j : Index M I U)
    (h : wordProd (switches D A M) w i j ≠ 0) :
    Walk D M i.1.1.val i.1.2 w ∧
      wordProd (switches D A M) w i j = wordProd (payload D A) w i.2 j.2 := by
  obtain ⟨⟨r,d⟩,x⟩ := i
  obtain ⟨q,y⟩ := j
  have he := routed D A M hm w r.val d x q y
  rw [tick_fin] at he
  rw [he] at h ⊢
  split_ifs at h ⊢ <;> simp_all

end TruthMines.Results.StrictStability
