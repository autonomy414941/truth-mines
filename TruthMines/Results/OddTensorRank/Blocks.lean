module

public import TruthMines.Results.OddTensorRank.Triangular

/-!
# Multiplication tensors viewed from two distinguished legs

The shared inputs have a total degree function. Holding them fixed, the
remaining input is sent to the output by a shift through that degree. The
block estimate allows relabelling and restriction inside each diagonal block.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor

namespace TruthMines.OddTensorRank

variable {K S X J : Type} [Field K]

/-- Matched sector of a two-site block decomposition. -/
def sector [DecidableEq J] (t : X → K) (f g : X → J) (j : J) : X → K :=
  fun x => if f x = j ∧ g x = j then t x else 0

theorem block_price [Finite X] [DecidableEq J] [Fintype J] [Nonempty J]
    (p : Price K S) (L : Layout S X) (t : X → K)
    {a b : S} {f g : X → J} (fa : L.At a f) (gb : L.At b g)
    (grade : J → ℕ) (bounded : ∀ j, grade j ≤ 1)
    (ht : ∀ x, t x ≠ 0 → f x = g x ∨ grade (f x) < grade (g x))
    (v : J → Obj K S) (nz : ∀ j, v j ≠ 0)
    (res : ∀ j, (Raw.of L (sector t f g j)).obj.Res (v j))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (one : ∑ j, w j = 1) :
    p.d a b * entropy w + ∑ j, w j * p (v j) ≤ p (Raw.of L t).obj := by
  let c := sector t f g
  have ht' (x : X) (h : t x ≠ 0) : grade (f x) ≤ grade (g x) :=
    (ht x h).elim (fun e => le_of_eq (congrArg _ e)) le_of_lt
  have he : ∑ j, c j = fun x => if grade (f x) = grade (g x) then t x else 0 := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (f x) (Finset.mem_univ _)]
    · by_cases h : t x = 0
      · simp [c,sector,h]
      rcases ht x h with h | h
      · simp [c,sector,h]
      · have hn : g x ≠ f x := fun e => h.ne (congrArg _ e.symm)
        simp [c,sector,h.ne,hn]
    · intro j _ hj
      simp [c,sector,Ne.symm hj]
  have support {j : J} {x : X} (h : c j x ≠ 0) : f x = j ∧ g x = j := by
    by_contra e
    simp [c,sector,e] at h
  have ra : Reads L c a := fun _ _ _ _ h k e =>
    (support h).1.symm.trans ((fa _ _ e).trans (support k).1)
  have rb : Reads L c b := fun _ _ _ _ h k e =>
    (support h).2.symm.trans ((gb _ _ e).trans (support k).2)
  have h := readable_entropy p L c a b ra rb w hw one fun j =>
    Raw.obj_ne.mp ((res j).ne (nz j))
  rw [he] at h
  refine le_trans (add_le_add_right (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (p.res (res j)) (hw j)) _) (h.trans ?_)
  exact triangular p L t (fa.then_apply grade) (gb.then_apply grade)
    (fun _ => bounded _) (fun _ => bounded _) ht'

/-- The shared-input layout and its total degree. -/
structure Window (S X : Type) where
  lay : Layout S X
  degree : X → ℕ
  span : ℕ
  bound : ∀ x, degree x ≤ span

namespace Window

variable (q : Window S X) (a b : S) (Y Z : Type)

/-- The input `Y` is at `a` and the output `Z` at `b`. -/
abbrev plane := q.lay.prod ((Layout.atom a Y).prod (Layout.atom b Z))

theorem at_row : (q.plane a b Y Z).At a (fun x => x.2.1) :=
  fun _ _ h => h.2.1 rfl

theorem at_col : (q.plane a b Y Z).At b (fun x => x.2.2) :=
  fun _ _ h => h.2.2 rfl

variable (K) [Finite X]

/-- Monomial multiplication with input length `r`. -/
abbrev shift (r : ℕ) : Raw K S :=
  .of (q.plane a b (Fin r) (Fin (r + q.span)))
    (fun x => if x.2.1.val + q.degree x.1 = x.2.2.val then 1 else 0)

theorem shift_ne [Nonempty X] {r : ℕ} (hr : 0 < r) : (q.shift K a b r).obj ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let y : Fin r := ⟨0, hr⟩
  let z : Fin (r + q.span) := ⟨q.degree x, by have := q.bound x; omega⟩
  apply Raw.obj_ne.mpr
  intro h
  have hz := congrFun h (x,y,z)
  change (if 0 + q.degree x = q.degree x then (1:K) else 0) = 0 at hz
  simp at hz

variable {K} {Y Z} [Finite Y] [Finite Z]

theorem submatrix (t : X × Y × Z → K) {U V : Type} [Finite U] [Finite V]
    (u : U → Y) (v : V → Z) (w : X × U × V → K)
    (he : ∀ x i j, t (x,u i,v j) = w (x,i,j)) :
    (Raw.of (q.plane a b Y Z) t).obj.Res (Raw.of (q.plane a b U V) w).obj := by
  let f (z : X × U × V) := (z.1, u z.2.1, v z.2.2)
  have h : (q.plane a b U V).Local (q.plane a b Y Z) f := fun _ _ _ e =>
    ⟨e.1, fun l => congrArg u (e.2.1 l), fun l => congrArg v (e.2.2 l)⟩
  rw [show w = fun x => t (f x) from funext (fun x => (he x.1 x.2.1 x.2.2).symm)]
  exact Obj.res_obj.mpr (Layout.res_pull t h)

theorem transpose (t : X × Y × Z → K) :
    (Raw.of (q.plane a b Y Z) t).obj.Res
      (Raw.of (q.plane b a Z Y) (fun x => t (x.1,x.2.2,x.2.1))).obj := by
  exact Obj.res_obj.mpr (Layout.res_pull t (f := fun x => (x.1, x.2.2, x.2.1))
    (M := q.plane b a Z Y) (L := q.plane a b Y Z) fun _ _ _ e => ⟨e.1, e.2.2, e.2.1⟩)

end Window

end TruthMines.OddTensorRank
