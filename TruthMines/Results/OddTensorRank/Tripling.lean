module

public import TruthMines.Results.OddTensorRank.Blocks

/-!
# Shifted tripling

We use the three sectors of Zhou's multiplication argument
(arXiv:2610.34273, Lemma 4.7). Reversing both distinguished indices in
the middle sector exchanges those two sites while fixing the shared inputs.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor

namespace TruthMines.OddTensorRank.Window

variable {K S X : Type} [Field K] [Finite X] [Nonempty X]

private def zone (c d x : ℕ) : Fin 3 :=
  if x < c then 0 else if x < d then 1 else 2

private def outside (j : Fin 3) : ℕ := if j = 1 then 0 else 1

private theorem inc (r s u v : ℕ) (h₁ : u ≤ v) (h₂ : v ≤ u + s) :
    zone r (2*r+s) u = zone (r+s) (2*r+s) v ∨
    outside (zone r (2*r+s) u) < outside (zone (r+s) (2*r+s) v) := by
  unfold zone outside
  split_ifs <;> omega

private lemma uniform_entropy :
    entropy (fun _ : Fin 3 => 1/3) = Real.logb 2 3 := by
  simp only [entropy, Fin.sum_univ_three, one_div, Real.logb_inv]
  ring

theorem tripling (q : Window S X) (p : Price K S) (a b : S) {r : ℕ} (hr : 0 < r) :
    p.d a b * Real.logb 2 3 +
      (2 * p (q.shift K a b r).obj + p (q.shift K b a r).obj) / 3 ≤
        p (q.shift K a b (3*r + q.span)).obj := by
  let s := q.span
  let n := 3 * r + s
  let Y := Fin n
  let Z := Fin (n + s)
  let t (x : X × Y × Z) : K := if x.2.1.val + q.degree x.1 = x.2.2.val then 1 else 0
  let f (i : Y) := zone r (2*r+s) i.val
  let g (i : Z) := zone (r+s) (2*r+s) i.val
  let v : Fin 3 → Obj K S := ![(q.shift K a b r).obj, (q.shift K b a r).obj,
    (q.shift K a b r).obj]
  let block (j : Fin 3) := sector t (fun x => f x.2.1) (fun x => g x.2.2) j
  have res (j : Fin 3) : (Raw.of (q.plane a b Y Z) (block j)).obj.Res (v j) := by
    fin_cases j
    · let u (i : Fin r) : Y := ⟨i.val, by unfold n; omega⟩
      let w (i : Fin (r+s)) : Z := ⟨i.val, by unfold n; omega⟩
      refine q.submatrix a b (block 0) u w (q.shift K a b r).val ?_
      intro x i k
      change (if f (u i) = 0 ∧ g (w k) = 0 then t (x,u i,w k) else 0) = _
      rw [ite_eq_left ⟨by simp [f,u,zone], by simp [g,w,zone]⟩]
    · let u (i : Fin r) : Z := ⟨2*r+s-1-i.val, by unfold n; omega⟩
      let w (i : Fin (r+s)) : Y := ⟨2*r+s-1-i.val, by unfold n; omega⟩
      refine (q.transpose a b (block 1)).trans
        (q.submatrix b a _ u w (q.shift K b a r).val ?_)
      intro x i k
      change (if f (w k) = 1 ∧ g (u i) = 1 then t (x,w k,u i) else 0) =
        if i.val + q.degree x = k.val then 1 else 0
      have h : f (w k) = 1 ∧ g (u i) = 1 := by
        dsimp only [f,g,w,u,zone]
        split_ifs <;> omega
      rw [ite_eq_left h]
      dsimp only [t,w,u]
      split_ifs <;> first | rfl | omega
    · let u (i : Fin r) : Y := ⟨2*r+s+i.val, by unfold n; omega⟩
      let w (i : Fin (r+s)) : Z := ⟨2*r+s+i.val, by unfold n; omega⟩
      refine q.submatrix a b (block 2) u w (q.shift K a b r).val ?_
      intro x i k
      change (if f (u i) = 2 ∧ g (w k) = 2 then t (x,u i,w k) else 0) =
        if i.val + q.degree x = k.val then 1 else 0
      have h : f (u i) = 2 ∧ g (w k) = 2 := by
        dsimp only [f,g,u,w,zone]
        split_ifs <;> omega
      rw [ite_eq_left h]
      dsimp only [t,w,u]
      split_ifs <;> first | rfl | omega
  have mono (x : X × Y × Z) (h : t x ≠ 0) :
      f x.2.1 = g x.2.2 ∨ outside (f x.2.1) < outside (g x.2.2) := by
    have e : x.2.1.val + q.degree x.1 = x.2.2.val := by simpa [t] using h
    exact inc r s _ _ (by omega) (by have hs : q.degree x.1 ≤ s := q.bound _; omega)
  have nz (j : Fin 3) : v j ≠ 0 := by
    fin_cases j <;> exact q.shift_ne K _ _ hr
  have h := block_price p _ t ((q.at_row a b Y Z).then_apply f)
    ((q.at_col a b Y Z).then_apply g) outside (by intro j; unfold outside; split <;> decide)
    mono v nz res (fun _ => 1/3) (by intro; norm_num) (by norm_num [Fin.sum_univ_three])
  rw [uniform_entropy, Fin.sum_univ_three] at h
  refine le_trans (le_of_eq ?_) h
  rw [show v 2 = v 0 by rfl, show v 0 = (q.shift K a b r).obj by rfl,
    show v 1 = (q.shift K b a r).obj by rfl]
  ring

end TruthMines.OddTensorRank.Window
