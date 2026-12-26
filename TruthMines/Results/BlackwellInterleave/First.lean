module

public import TruthMines.Results.BlackwellInterleave.Orientation

/-!
# Forming pairs and singletons

Lay out the left heavy letters in disjoint pairs, with the remaining
selected coordinates all nonheavy on the left. The orientation swaps
can then be disclosed together.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Interleave

open Finset Filter Real
open scoped Classical

namespace First

open Lists
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {p q m : ℕ}

abbrev Places (p q : ℕ) := (Fin p × Bool) ⊕ Fin q

def pattern (u : Places p q → Prop) : Prop :=
  (∀ i, u (.inl (i,true)) ↔ ¬ u (.inl (i,false))) ∧ (∀ j, ¬ u (.inr j))

theorem count_marks (u : Places p q → Prop) (h : pattern u) : weight u = p := by
  rw [weight_sum,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hh (i : Fin p) : ∑ b, (if u (.inl (i,b)) then 1 else (0 : ℕ)) = 1 := by
    rw [Fintype.sum_bool]
    by_cases hz : u (.inl (i,false)) <;> simp [h.1,hz]
  simp only [hh]
  simp [h.2]

abbrev Source (p q : ℕ) := Word Bool p × Words Cell Spot p q

def draw (w : Source p q) : Places p q → Bend
  | .inl (i,true) => (scatter (w.1 i) (w.2.1 i)).1
  | .inl (i,false) => (scatter (w.1 i) (w.2.1 i)).2
  | .inr j => .inr (w.2.2 j)

private theorem draw_eq {X : Type} (x : Bend → X) (w v : Source p q) :
    x ∘ draw w = x ∘ draw v ↔
      (∀ i, Prod.map x x (scatter (w.1 i) (w.2.1 i)) =
        Prod.map x x (scatter (v.1 i) (v.2.1 i))) ∧
      (∀ j, x (.inr (w.2.2 j)) = x (.inr (v.2.2 j))) := by
  simp only [funext_iff,Sum.forall,Prod.forall,Bool.forall_bool,Function.comp_apply,draw,
    Prod.map,Prod.mk.injEq]
  exact and_congr (forall_congr' fun _ ↦ and_comm) Iff.rfl

private theorem left_eq (w v : Source p q) :
    lx ∘ draw w = lx ∘ draw v ↔
      w.1 = v.1 ∧ read p q px nx w.2 = read p q px nx v.2 := by
  rw [draw_eq]
  simp only [scatter_left]
  simp [lx,Lists.read,Prod.map,block,funext_iff,and_assoc,forall_and]

private theorem right_eq (w v : Source p q) (h : w.1 = v.1) :
    ly ∘ draw w = ly ∘ draw v ↔ read p q py ny w.2 = read p q py ny v.2 := by
  rw [draw_eq,h]
  simp only [scatter_right]
  simp [ly,Lists.read,Prod.map,block,funext_iff]

private theorem draw_inj : Function.Injective (draw (p := p) (q := q)) := by
  intro w v hw
  obtain ⟨hl,ha⟩ := (left_eq w v).mp (by rw [hw])
  have hb := (right_eq w v hl).mp (by rw [hw])
  exact Prod.ext hl (((joint_pair.block_joint p).product (joint_light.block_joint q))
    (Prod.ext ha hb))

private theorem draw_mem (w : Source p q) : template heavy pattern (draw w) :=
  ⟨fun _ ↦ scatter_mem _ _,fun _ ↦ Bool.false_ne_true⟩

private theorem covers (z : Places p q → Bend) (h : template heavy pattern z) :
    ∃ w, draw w = z := by
  choose v hv using fun i ↦ scatter_cover (z (.inl (i,true))) (z (.inl (i,false))) (h.1 i)
  have he (j : Fin q) : ∃ t, Sum.inr t = z (.inr j) := by
    have hh : ¬ heavy (z (.inr j)) := h.2 j
    cases hz : z (.inr j) <;> simp [hz,heavy] at hh ⊢
  choose t ht using he
  refine ⟨(Prod.fst ∘ v,Prod.snd ∘ v,t),?_⟩
  funext i
  rcases i with ⟨j,_|_⟩|l
  · exact congrArg Prod.snd (hv j)
  · exact congrArg Prod.fst (hv j)
  · exact ht l

private def group (p q : ℕ) : Source p q ≃
    Subtype (template (heavy : Bend → Prop) (pattern (p := p) (q := q))) :=
  branchEquiv draw draw_inj draw_mem covers

theorem form {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hi : Room m (Places p q) p (2/7) δ)
    (hu : shortage (heavy : Bend → Prop) m δ ≤ δ)
    (h : Profit (read p q px (nx : Spot → _)) (read p q py ny) d) :
    Profit (block m (lx : Bend → _)) (block m ly) (d * (1-2*δ)) := by
  have : Nonempty (Subtype (template (heavy : Bend → Prop) (pattern (p := p) (q := q)))) :=
    Nonempty.map (group p q) inferInstance
  rw [← proportion_bend] at hi
  apply use_one heavy pattern joint_elbow local_heavy count_marks _ hi hu hd hδ
  apply h.masked (group p q)
  · intro i j w v; exact left_eq _ _
  · intro i w v; exact right_eq _ _ rfl

end First

end TruthMines.BMC.Corner.Interleave
