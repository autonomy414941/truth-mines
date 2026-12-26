module

public import TruthMines.Results.Martin.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A Borel action of a countably generated free group -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


instance : StandardBorelSpace FreePart := measurable_free.standardBorel
abbrev Source := X × FreePart

def route (a : Alphabet) (i : Row) : ℕ ≃ ℕ :=
  match a with
  | .inl n => left (letter n)
  | .inr r => if i = none then Equiv.refl ℕ else left (extra r)

def addPattern (a : Alphabet) (b : X) : X :=
  match a with
  | .inl _ => 0
  | .inr r => pattern (b r)

def arrow (a : Alphabet) (b x : X) := relabel (route a) x + addPattern a b

theorem arrow_measurable (a : Alphabet) :
    Measurable (fun z : Source => arrow a z.1 z.2.val) := by
  refine ((relabel_law (route a)).measurable.comp measurable_snd.subtype_coe).add ?_
  cases a with
  | inl n => exact measurable_const
  | inr r =>
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro n
    by_cases h : i = none
    · simp only [addPattern,pattern,h,ite_true]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
    · simp only [addPattern,pattern,h,ite_false]
      exact measurable_const

theorem arrow_aux (a : Alphabet) (b x : X) :
    arrow a b x aux = auxAction (FreeGroup.of a) (x aux) := by
  funext n
  cases a <;> simp [arrow,route,addPattern,auxAction,relabel,aux,pattern,extra,letter]

theorem arrow_free (a : Alphabet) (b x : X) : arrow a b x ∈ FreePart ↔ x ∈ FreePart :=
  free_iff (arrow_aux a b x)

theorem arrow_bij (a : Alphabet) (b : X) : Function.Bijective (arrow a b) := by
  let e := route a
  let inv := relabel (fun i => (e i).symm)
  have hl (x : X) : inv (relabel e x) = x := by
    funext r i; exact congrArg (x r) ((e r).apply_symm_apply i)
  have hr (x : X) : relabel e (inv x) = x := by
    funext r i; exact congrArg (x r) ((e r).symm_apply_apply i)
  exact (Equiv.addRight (addPattern a b)).bijective.comp
    (show Function.Bijective (relabel e) from ⟨Function.LeftInverse.injective hl,
      Function.RightInverse.surjective hr⟩)

def movePoint (a : Alphabet) (p : Source) : Source :=
  (p.1,⟨arrow a p.1 p.2.val,(arrow_free _ _ _).mpr p.2.property⟩)

theorem move_bij (a : Alphabet) : Function.Bijective (movePoint a) := by
  constructor
  · rintro ⟨b,x⟩ ⟨c,y⟩ h
    obtain rfl : b = c := congrArg Prod.fst h
    exact Prod.ext rfl (Subtype.ext ((arrow_bij a b).1
      (congrArg (fun p : Source => p.2.val) h)))
  · rintro ⟨b,x⟩
    obtain ⟨z,hz⟩ := (arrow_bij a b).2 x.val
    have hh := (arrow_free a b z).mp (hz.symm ▸ x.property)
    exact ⟨(b,⟨z,hh⟩),Prod.ext rfl (Subtype.ext hz)⟩

def generator (a : Alphabet) : Equiv.Perm Source := Equiv.ofBijective _ (move_bij a)

theorem move_measurable (a : Alphabet) : Measurable (generator a) :=
  measurable_fst.prodMk (arrow_measurable a).subtype_mk

def action : Γ →* Equiv.Perm Source := FreeGroup.lift fun a => (generator a)⁻¹

@[simp] theorem action_of (a : Alphabet) :
    action (FreeGroup.of a) = (generator a)⁻¹ := FreeGroup.lift_apply_of

theorem action_measurable (g : Γ) : Measurable (action g) := by
  induction g using FreeGroup.induction_on with
  | one => rw [map_one]; exact measurable_id
  | of a =>
    rw [action_of]
    apply ((move_measurable a).measurableEmbedding (generator a).injective).measurable_comp_iff.mp
    simp [Equiv.Perm.inv_def,Function.comp_def,measurable_id']
  | inv_of a _ => rw [map_inv,action_of,inv_inv]; exact move_measurable _
  | mul g h hg hh => rw [map_mul,Equiv.Perm.coe_mul]; exact hg.comp hh


theorem action_aux (g : Γ) (p : Source) :
    (action g p).2.val aux = auxAction g⁻¹ (p.2.val aux) := by
  induction g using FreeGroup.induction_on generalizing p with
  | one =>
    rw [map_one,Equiv.Perm.one_apply,inv_one]
    funext i
    exact congrArg (p.2.val aux) (idx.injective (show idx i = idx (left 1 i) by simp))
  | of a =>
    rw [action_of,Equiv.Perm.inv_def]
    let q := (generator a).symm p
    have hh : p.2.val aux = auxAction (FreeGroup.of a) (q.2.val aux) := by
      have hh : (generator a q).2.val aux = auxAction (FreeGroup.of a) (q.2.val aux) :=
        arrow_aux a q.1 q.2
      rwa [show generator a q = p from (generator _).apply_symm_apply _] at hh
    change q.2.val aux = _
    rw [hh,aux_mul,mul_inv_cancel]
    funext i
    exact congrArg (q.2.val aux) (idx.injective (show idx i = idx (left 1 i) by simp))
  | inv_of a _ =>
    rw [map_inv,action_of,inv_inv,inv_inv]
    exact arrow_aux a p.1 p.2
  | mul g h hg hh =>
    rw [map_mul,Equiv.Perm.mul_apply,hg,hh,aux_mul,mul_inv_rev]

theorem action_free (g : Γ) (p : Source) (h : action g p = p) : g = 1 := by
  have he := action_aux g p
  rw [h] at he
  exact inv_eq_one.mp (p.2.property _ (congrFun he.symm))

end TruthMines.Results.Martin
