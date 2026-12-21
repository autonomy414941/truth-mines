-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Boolean

/-!
# Bounded quantification and enumeration of the header reductions

The polynomial hierarchy is presented as finite Boolean closure and
bounded projections. A projection uses a specific polynomial determined
by a fixed integer. A free length-dependent sequence of witness bounds
could encode arbitrary unary advice.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Switch Rates
noncomputable section

inductive Quantified (C : Family) : Language → Prop
  | basic {X} (h : X ∈ C) : Quantified C X
  | gate {X Y} (hx : Quantified C X) (hy : Quantified C Y) : Quantified C (nand X Y)
  | project {X Y} (hx : Quantified C X) (b : Bool) (d : ℕ)
      (h : ∀ x : Key, Y x = true ↔ ∃ y : Key, y.1 ≤ (x.1+1)^d ∧
        X (Request.row b x y).encode = true) : Quantified C Y

def hierarchy (C : Family) : Family := {X | Quantified C X}

lemma boolean_hierarchy (C : Family) : boolean C ⊆ hierarchy C := by
  intro X hx
  change Built C X at hx
  change Quantified C X
  induction hx with
  | basic h => exact .basic h
  | gate _ _ h g => exact .gate h g

variable (F : Seeds) {P : Library} {A : Table}

theorem Valid.project_bit (h : Valid (tagged P) A) (b : Bool) {X : Language}
    (hx : ∀ x, X x = true ↔ b = tally A x) : X ∈ hierarchy (innerClass F P A) := by
  let N : Language := fun z ↦ inner P z A
  have hn : N ∈ innerClass F P A := ⟨.ident,fun _ ↦ rfl⟩
  have hc := boolean_hierarchy _ (show complement N ∈ boolean (innerClass F P A)
    from (Built.basic hn).neg)
  refine Quantified.project hc b 1 fun x ↦ ?_
  obtain ⟨u,hu,he⟩ := h.suffix x
  simp only [hx,complement,N,inner_row,Bool.not_eq_true',he,pow_one]
  exact ⟨fun g ↦ ⟨u,by omega,g,rfl⟩,fun ⟨_,_,g,_⟩ ↦ g⟩

theorem Valid.tally_in (h : Valid (tagged P) A) :
    tally A ∈ hierarchy (innerClass F P A) ∧
    complement (tally A) ∈ hierarchy (innerClass F P A) :=
  ⟨h.project_bit F true (fun _ ↦ eq_comm),
    h.project_bit F false (fun x ↦ by cases he : tally A x <;> simp [complement,he])⟩

variable (P)

lemma deterministic {T : ℕ} {f : Cube Query → Bool} (hf : FullQuery T f) :
    Controlled T (fun x ↦ yes (f x)) := by
  have he : accepts (fun _ : Unit ↦ f) = (fun x ↦ yes (f x)) := by
    funext x
    simp [accepts]
  rw [← he]
  intro I inst b v B hb hc
  exact random_control (f := fun _ : Unit ↦ f) (fun _ ↦ hf) hb hc

def onHeader (e : MapExpr) : Observer where
  clock n := 2*n+1+e.clock F n
  polynomial := (((Poly.const 2).mul Poly.id).add (.const 1)).add (e.polynomial F)
  covers _ := Nat.le_add_right _ _
  read n u := yes ((tagged P).head (e.apply F (ones n)) u)
  bounded n := by
    intro u v h
    have ht : (e.apply F (ones n)).1 ≤ 2*n+1+e.clock F n :=
      (e.bound F (ones n)).trans (Nat.le_add_left _ _)
    exact congrArg yes ((tagged P).head_dep _ u v fun a ha ↦ h a (ha.trans ht))
  controlled n := deterministic (((tagged P).full _).up
    ((e.bound F (ones n)).trans (Nat.le_add_left _ _)))

/-- Both enumeration maps have explicit right inverses on their ranges. -/
def together (M : ℕ → Observer) (i : ℕ) : Observer :=
  if (Nat.unpair i).1 = 0 then onHeader F P (MapExpr.enum (Nat.unpair i).2)
  else M (Nat.unpair i).2

@[simp] lemma together_header (M : ℕ → Observer) (e : MapExpr) :
    together F P M (Nat.pair 0 e.encode) = onHeader F P e := by simp [together]

@[simp] lemma together_other (M : ℕ → Observer) (i : ℕ) :
    together F P M (Nat.pair 1 i) = M i := by simp [together]

end
end TruthMines.BooleanOracle.Oracle
