module

public import TruthMines.Results.StrictStability.Controller
public import TruthMines.Results.StrictStability.Reading
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Fintype.Pi

/-! A packet fills in the unobserved letters on every wire of a single
edge. The set of packets is finite and independent of the period. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

variable {E I : Type} (D : Device E I)

abbrev Packet := Σ e : E, (i : I) → List.Vector Bool (D.speed e i - 1)

def portion (p : Packet D) (i : I) : Word := (p.2 i).val ++ [D.out p.1 i]

@[simp] theorem portion_length (p : Packet D) (i : I) :
    (portion D p i).length = D.speed p.1 i := by
  rw [portion,List.length_append,(p.2 i).property]
  have := D.positive p.1 i
  simp; omega

def tape (w : List (Packet D)) (i : I) : Word := w.flatMap (fun p => portion D p i)

@[simp] theorem tape_nil (i : I) : tape D [] i = [] := rfl
@[simp] theorem tape_cons (p : Packet D) (w : List (Packet D)) (i : I) :
    tape D (p::w) i = portion D p i ++ tape D w i := List.flatMap_cons
@[simp] theorem tape_append (u v : List (Packet D)) (i : I) :
    tape D (u++v) i = tape D u i ++ tape D v i := List.flatMap_append

theorem tape_length (w : List (Packet D)) (i : I) : w.length ≤ (tape D w i).length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [tape_cons,List.length_append,portion_length,List.length_cons]
    have := D.positive p.1 i
    omega

theorem tape_ne {w : List (Packet D)} (hw : w ≠ []) (i : I) : tape D w i ≠ [] :=
  List.length_pos_iff.mp ((List.length_pos_iff.mpr hw).trans_le (tape_length D w i))

theorem tape_infix {v w : List (Packet D)} (h : v <:+: w) (i : I) :
    tape D v i <:+: tape D w i := by
  obtain ⟨p,t,rfl⟩ := h
  rw [tape_append,tape_append]
  exact List.infix_append _ _ _

def admissibleEdge (M r : ℕ) (d : Bool) (e : E) :=
  D.src e = d ∧ D.allow e (2^M ∣ r+1) (¬2 ∣ r+1)

def Walk (M : ℕ) : ℕ → Bool → List (Packet D) → Prop
  | _,_,[] => True
  | r,d,p::w => admissibleEdge D M r d p.1 ∧ Walk M (r+1) (D.dst p.1) w

def finish : Bool → List (Packet D) → Bool
  | d,[] => d
  | _,p::w => finish (D.dst p.1) w

theorem finish_append (d : Bool) (v w : List (Packet D)) :
    finish D d (v++w) = finish D (finish D d v) w := by
  induction v generalizing d with
  | nil => rfl
  | cons p v ih => exact ih _

theorem walk_append (M r : ℕ) (d : Bool) (v w : List (Packet D)) :
    Walk D M r d (v++w) ↔
      Walk D M r d v ∧ Walk D M (r+v.length) (finish D d v) w := by
  induction v generalizing r d with
  | nil => simp [Walk,finish]
  | cons p v ih =>
    rw [List.cons_append,Walk,ih,Walk,and_assoc,finish,List.length_cons,
      show r+1+v.length = r+(v.length+1) by omega]

theorem walk_infix {M r : ℕ} {d : Bool} {v w : List (Packet D)} (hw : Walk D M r d w)
    (hi : v <:+: w) : ∃ a b, Walk D M a b v := by
  obtain ⟨p,t,rfl⟩ := hi
  exact ⟨_,_,((walk_append _ _ _ _ _ _).mp ((walk_append _ _ _ _ _ _).mp hw).1).2⟩

theorem test_mod {M r a : ℕ} (hm : 0 < M) (h : r ≡ a [MOD 2^M]) (d : Bool) (e : E) :
    admissibleEdge D M r d e ↔ admissibleEdge D M a d e := by
  have he := h.add_right 1
  have h₁ : 2^M ∣ r+1 ↔ 2^M ∣ a+1 := he.dvd_iff (dvd_refl _)
  have h₂ : 2 ∣ r+1 ↔ 2 ∣ a+1 := he.dvd_iff (dvd_pow_self _ hm.ne')
  simp only [admissibleEdge,h₁,h₂]

theorem walk_mod {M r a : ℕ} (hm : 0 < M) (h : r ≡ a [MOD 2^M]) (d : Bool)
    (w : List (Packet D)) : Walk D M r d w ↔ Walk D M a d w := by
  induction w generalizing r a d with
  | nil => rfl
  | cons p w ih => rw [Walk,Walk,test_mod D hm h,ih (h.add_right 1)]

end TruthMines.Results.StrictStability
