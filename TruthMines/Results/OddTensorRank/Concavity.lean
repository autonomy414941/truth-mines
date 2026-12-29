module

public import TruthMines.Results.OddTensorRank.Blocks

/-!
# The two-block inequality for multiplication

Following Zhou (arXiv:2610.34273, Lemma 4.4), multiply by a two-dimensional
wire. The first input block gives a section of the substitution of two
variables for the wire basis. The second consists of adjacent differences
in the kernel. A kernel input contributes zero in the first output block.
All computations use integer coefficients and also work in characteristic two.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor

namespace TruthMines.OddTensorRank.Window

variable {K S X Y Z : Type} [Field K]

private def entry (q : Window S X) {r : ℕ}
    (i : Y → Bool → Fin r) (j : Z → Bool → Fin (r + q.span))
    (u : Y → Bool → K) (v : Z → Bool → K) (x : X × Y × Z) (c : Bool) : K :=
  u x.2.1 c * ((if (i x.2.1 c).val + q.degree x.1 = (j x.2.2 c).val then 1 else 0) *
    v x.2.2 c)

private theorem act [Finite X] [Finite Y] [Finite Z] (q : Window S X)
    (p : Price K S) (a b : S) {r : ℕ}
    (i : Y → Bool → Fin r) (j : Z → Bool → Fin (r + q.span))
    (u : Y → Bool → K) (v : Z → Bool → K) :
    p (Raw.of (q.plane a b Y Z) (fun x =>
      entry q i j u v x false + entry q i j u v x true)).obj ≤
      p (q.shift K a b r).obj + p.d a b := by
  let A := q.plane a b Y Z
  let B := Layout.wire a b Bool
  let T := (q.shift K a b r).prod (Raw.edge K a b Bool)
  let f (z : (X × Y × Z) × Bool × Bool) : T.X :=
    ((z.1.1, i z.1.2.1 z.2.1, j z.1.2.2 z.2.2), z.2)
  let g (z : (X × Y × Z) × Bool × Bool) := u z.1.2.1 z.2.1 * v z.1.2.2 z.2.2
  have hf : (A.prod B).Local T.lay f := by
    intro k x y h
    exact ⟨⟨h.1.1,fun e => congrArg₂ i (h.1.2.1 e) (h.2.1 e),
      fun e => congrArg₂ j (h.1.2.2 e) (h.2.2 e)⟩, h.2⟩
  have hu : (A.prod B).At a (fun z => u z.1.2.1 z.2.1) :=
    fun _ _ h => congrArg₂ u (h.1.2.1 rfl) (h.2.1 rfl)
  have hv : (A.prod B).At b (fun z => v z.1.2.2 z.2.2) :=
    fun _ _ h => congrArg₂ v (h.1.2.2 rfl) (h.2.2 rfl)
  have e : (fun x => entry q i j u v x false + entry q i j u v x true) =
      fun x => ∑ z, T.val (f (x,z)) * g (x,z) := by
    funext x
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, T, Raw.edge, shift,
      Raw.of, tmul_apply, wire, f, g, entry, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    ring
  rw [e]
  refine (p.res (x := T.obj) (Obj.res_obj.mpr (Layout.res_pull_contract T.val hf
    (hu.pure.mul hv.pure)))).trans ?_
  unfold T
  rw [Raw.prod_obj]
  refine (p.mul_le ..).trans ?_
  rw [p.edge, show bits Bool = 1 by norm_num [bits], mul_one]

private abbrev Cell (n : ℕ) := Fin (n+2) ⊕ Fin n

private def row {n : ℕ} : Cell n → Bool → Fin (n+1)
  | .inl y, _ => ⟨min y.val n, by omega⟩
  | .inr y, false => ⟨y.val+1, by omega⟩
  | .inr y, true => ⟨y.val, by omega⟩

private def rowWeight (K : Type) [Field K] {n : ℕ} : Cell n → Bool → K
  | .inl y, false => if y.val ≤ n then 1 else 0
  | .inl y, true => if y.val ≤ n then 0 else 1
  | .inr _, false => -1
  | .inr _, true => 1

private def col {n s : ℕ} : Cell (n+s) → Bool → Fin (n+1+s)
  | .inl z, false => ⟨min z.val (n+s), by omega⟩
  | .inl z, true => ⟨z.val-1, by omega⟩
  | .inr z, _ => ⟨z.val, by omega⟩

private def colWeight (K : Type) [Field K] {m : ℕ} : Cell m → Bool → K
  | .inl z, false => if z.val ≤ m then 1 else 0
  | .inl z, true => if z.val = 0 then 0 else 1
  | .inr _, false => 0
  | .inr _, true => 1

variable (K)

private theorem projection {n s d : ℕ} (h : d ≤ s) (i : Fin (n+1))
    (z : Fin (n+s+2)) (c : Bool) :
    (if i.val + d = (col (n := n) (s := s) (.inl z) c).val then (1:K) else 0) *
      colWeight K (Sum.inl z : Cell (n+s)) c =
      if i.val + d + c.toNat = z.val then 1 else 0 := by
  cases c with
  | false =>
    by_cases hz : z.val ≤ n+s
    · simp [col, colWeight, hz]
    · have he : i.val + d ≠ z.val := by omega
      simp [col, colWeight, hz, he]
  | true =>
    by_cases hz : z.val = 0
    · have he : i.val + d + 1 ≠ z.val := by omega
      simp only [col, colWeight, hz, ↓reduceIte, mul_zero, Bool.toNat]
      simp
    · have he : i.val + d = z.val-1 ↔ i.val + d + 1 = z.val := by omega
      simp only [col, colWeight, hz, ↓reduceIte, mul_one, Bool.toNat, he]
      rfl

private def matrix (q : Window S X) (n : ℕ) (x : X × Cell n × Cell (n + q.span)) : K :=
  entry q row (col (n := n)) (rowWeight K) (colWeight K) x false +
    entry q row (col (n := n)) (rowWeight K) (colWeight K) x true

private theorem large (q : Window S X) (x : X) {n : ℕ}
    (i : Fin (n+2)) (j : Fin (n+q.span+2)) :
    matrix K q n (x,.inl i,.inl j) = if i.val + q.degree x = j.val then 1 else 0 := by
  dsimp only [matrix, entry]
  rw [projection K (q.bound _), projection K (q.bound _)]
  by_cases h : i.val ≤ n
  · simp [row, rowWeight, h]
  · have hi : n + q.degree x + 1 = i.val + q.degree x := by omega
    simp [row, rowWeight, h, min_eq_right (not_le.mp h).le, hi]

private theorem vanish (q : Window S X) (x : X) {n : ℕ}
    (i : Fin n) (j : Fin (n+q.span+2)) : matrix K q n (x,.inr i,.inl j) = 0 := by
  dsimp only [matrix, entry]
  rw [projection K (q.bound _), projection K (q.bound _)]
  simp [row, rowWeight, add_right_comm i.val 1 (q.degree x)]
  change ((if i.val + q.degree x + 1 = j.val then (-1:K) else 0) +
    if i.val + q.degree x + 1 = j.val then (1:K) else 0) = 0
  split <;> simp

private theorem small (q : Window S X) (x : X) {n : ℕ}
    (i : Fin n) (j : Fin (n + q.span)) :
    matrix K q n (x,.inr i,.inr j) = if i.val + q.degree x = j.val then 1 else 0 := by
  simp [matrix, entry, row, rowWeight, col, colWeight]
  rfl

private def mark {n : ℕ} : Cell n → Bool
  | .inl _ => false
  | .inr _ => true

variable {K} [Finite X] [Nonempty X]

theorem two_blocks (q : Window S X) (p : Price K S) (a b : S) {n : ℕ} (hn : 0 < n)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    p.d a b * entropy (fun j : Bool => if j then 1 - θ else θ) +
      (θ * p (q.shift K a b (n+2)).obj + (1 - θ) * p (q.shift K a b n).obj) ≤
      p (q.shift K a b (n+1)).obj + p.d a b := by
  let L := q.plane a b (Cell n) (Cell (n+q.span))
  let t := matrix K q n
  let v (j : Bool) := if j then (q.shift K a b n).obj else (q.shift K a b (n+2)).obj
  let block (j : Bool) := sector t (fun x => mark x.2.1) (fun x => mark x.2.2) j
  have res (j : Bool) : (Raw.of L (block j)).obj.Res (v j) := by
    cases j with
    | false =>
      let w (i : Fin (n+2+q.span)) : Cell (n+q.span) := .inl ⟨i.val, by omega⟩
      refine q.submatrix a b (block false) Sum.inl w (q.shift K a b (n+2)).val ?_
      intro x i k
      exact large K q x i ⟨k.val, by omega⟩
    | true =>
      refine q.submatrix a b (block true) Sum.inr Sum.inr (q.shift K a b n).val ?_
      intro x i k
      exact small K q x i k
  have inc (x : X × Cell n × Cell (n + q.span)) (hx : t x ≠ 0) :
      mark x.2.1 = mark x.2.2 ∨ (mark x.2.1).toNat < (mark x.2.2).toNat := by
    rcases x with ⟨x, i|i, j|j⟩
    · exact .inl rfl
    · exact .inr (show (0:ℕ) < 1 by decide)
    · exact False.elim (hx (vanish K q x i j))
    · exact .inl rfl
  have nz (j : Bool) : v j ≠ 0 := by
    cases j
    · exact q.shift_ne K a b (by omega : 0 < n+2)
    · exact q.shift_ne K a b hn
  have h := block_price p L t ((q.at_row a b _ _).then_apply mark)
    ((q.at_col a b _ _).then_apply mark) Bool.toNat (by rintro (_|_) <;> decide)
    inc v nz res (fun j => if j then 1 - θ else θ)
    (by rintro (_|_); exact hθ; exact sub_nonneg.mpr hθ') (by simp)
  rw [Fintype.sum_bool, add_comm ((if true then _ else _) * _)] at h
  exact h.trans (act q p a b row (col (n := n)) (rowWeight K) (colWeight K))

end TruthMines.OddTensorRank.Window
