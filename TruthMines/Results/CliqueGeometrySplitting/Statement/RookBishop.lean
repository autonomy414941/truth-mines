module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.CliqueGeometrySplitting.Statement.CoherentConfig

/-!
# Rank-4 Rook–Bishop Primitive Coherent Configuration Witness Family

Constructs the rank-4 primitive coherent configuration `rookBishopPCC k` on
`RookBishopVertex k = ZMod (2 * k + 1) × ZMod (2 * k + 1)` (`k ≥ 2`) used in
`Claim.rookBishopPCC_exists_discrete_pins`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CliqueGeometrySplitting

/-! ## Explicit Rank-4 Primitive Coherent Configuration Satisfiability Witness Family -/

/-- Vertex carrier `(ℤ / (2k + 1)ℤ)²` for the rank-4 Rook–Bishop coherent configuration family. -/
abbrev RookBishopVertex (k : ℕ) : Type :=
  ZMod (2 * k + 1) × ZMod (2 * k + 1)

/-- Pair coloring on `(ℤ / (2k + 1)ℤ)²` with `4` colors:
`0` (diagonal), `1` (horizontal/vertical Rook lines), `2` (diagonal/anti-diagonal Bishop lines),
and `3` (non-Queen complement). -/
def rookBishopColor {k : ℕ} (u v : RookBishopVertex k) : Fin 4 :=
  if u = v then 0
  else if u.1 = v.1 ∨ u.2 = v.2 then 1
  else if u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2 then 2
  else 3

private def rbSwapColor : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

/-- Explicit intersection numbers `p^c_{i, j}` of the rank-4 Rook–Bishop configuration on
`(ℤ / (2k + 1)ℤ)²` for `k ≥ 2`. -/
def rookBishopP (k : ℕ) (c i j : Fin 4) : ℕ :=
  match c.1, i.1, j.1 with
  | 0, 0, 0 => 1
  | 0, 1, 1 => 4 * k
  | 0, 2, 2 => 4 * k
  | 0, 3, 3 => 4 * k * (k - 1)
  | 1, 0, 1 => 1
  | 1, 1, 0 => 1
  | 1, 1, 1 => 2 * k - 1
  | 1, 1, 2 => 2
  | 1, 2, 1 => 2
  | 1, 2, 2 => 2
  | 1, 1, 3 => 2 * k - 2
  | 1, 3, 1 => 2 * k - 2
  | 1, 2, 3 => 4 * k - 4
  | 1, 3, 2 => 4 * k - 4
  | 1, 3, 3 => (2 * k - 2) * (2 * k - 3)
  | 2, 0, 2 => 1
  | 2, 2, 0 => 1
  | 2, 2, 2 => 2 * k - 1
  | 2, 2, 1 => 2
  | 2, 1, 2 => 2
  | 2, 1, 1 => 2
  | 2, 2, 3 => 2 * k - 2
  | 2, 3, 2 => 2 * k - 2
  | 2, 1, 3 => 4 * k - 4
  | 2, 3, 1 => 4 * k - 4
  | 2, 3, 3 => (2 * k - 2) * (2 * k - 3)
  | 3, 0, 3 => 1
  | 3, 3, 0 => 1
  | 3, 1, 1 => 2
  | 3, 1, 2 => 4
  | 3, 2, 1 => 4
  | 3, 2, 2 => 2
  | 3, 1, 3 => 4 * k - 6
  | 3, 3, 1 => 4 * k - 6
  | 3, 2, 3 => 4 * k - 6
  | 3, 3, 2 => 4 * k - 6
  | 3, 3, 3 => 4 * k * (k - 1) - (8 * k - 11)
  | _, _, _ => 0

private lemma rb_inv_two (k : ℕ) :
    ((k : ZMod (2 * k + 1)) + 1) * (2 : ZMod (2 * k + 1)) = 1 := by
  have h0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h0
  linear_combination h0

private lemma rb_two_mul_eq_zero {k : ℕ} {x : ZMod (2 * k + 1)} (h : 2 * x = 0) : x = 0 := by
  calc
    x = 1 * x := (one_mul x).symm
    _ = (((k : ZMod (2 * k + 1)) + 1) * 2) * x := by rw [rb_inv_two k]
    _ = ((k : ZMod (2 * k + 1)) + 1) * (2 * x) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma rb_rook_bishop_disj {k : ℕ} {u v : RookBishopVertex k} (huv : u ≠ v)
    (hR : u.1 = v.1 ∨ u.2 = v.2) :
    ¬ (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by
  rcases hR with hx | hy <;> rintro (hs | hd)
  · exact huv (Prod.ext hx (by linear_combination hs - hx))
  · exact huv (Prod.ext hx (by linear_combination hx - hd))
  · exact huv (Prod.ext (by linear_combination hs - hy) hy)
  · exact huv (Prod.ext (by linear_combination hd + hy) hy)

private lemma rookBishopColor_eq_zero_iff {k : ℕ} {u v : RookBishopVertex k} :
    rookBishopColor u v = 0 ↔ u = v := by
  unfold rookBishopColor
  by_cases huv : u = v
  · simp [huv]
  · split_ifs <;> simp [huv]

private lemma rookBishopColor_eq_one_iff {k : ℕ} {u v : RookBishopVertex k} :
    rookBishopColor u v = 1 ↔ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) := by
  unfold rookBishopColor
  by_cases huv : u = v
  · simp [huv]
  · by_cases hR : u.1 = v.1 ∨ u.2 = v.2
    · simp [huv, hR]
    · split_ifs <;> simp [huv, hR]

private lemma rookBishopColor_eq_two_iff {k : ℕ} {u v : RookBishopVertex k} :
    rookBishopColor u v = 2 ↔
      u ≠ v ∧ (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by
  unfold rookBishopColor
  by_cases huv : u = v
  · simp [huv]
  · by_cases hR : u.1 = v.1 ∨ u.2 = v.2
    · have hnB := rb_rook_bishop_disj huv hR
      simp [huv, hR, hnB]
    · by_cases hB : u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2 <;>
        simp [huv, hR, hB]

private lemma rookBishopColor_eq_three_iff {k : ℕ} {u v : RookBishopVertex k} :
    rookBishopColor u v = 3 ↔
      u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ u.1 + u.2 ≠ v.1 + v.2 ∧ u.1 - u.2 ≠ v.1 - v.2 := by
  unfold rookBishopColor
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hR : u.1 = v.1 ∨ u.2 = v.2
    · simp only [huv, ↓reduceIte, hR]
      tauto
    · by_cases hB : u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2
      · simp only [huv, ↓reduceIte, hR, hB]
        tauto
      · simp only [huv, ↓reduceIte, hR, hB]
        tauto

private def rbRotEquiv (k : ℕ) : RookBishopVertex k ≃ RookBishopVertex k where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p := (((k : ZMod (2 * k + 1)) + 1) * (p.1 + p.2),
    ((k : ZMod (2 * k + 1)) + 1) * (p.1 - p.2))
  left_inv p := by
    rcases p with ⟨x, y⟩
    ext <;> dsimp
    · calc
        ((k : ZMod (2 * k + 1)) + 1) * ((x + y) + (x - y))
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * x := by ring
        _ = x := by rw [rb_inv_two k, one_mul]
    · calc
        ((k : ZMod (2 * k + 1)) + 1) * ((x + y) - (x - y))
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * y := by ring
        _ = y := by rw [rb_inv_two k, one_mul]
  right_inv p := by
    rcases p with ⟨s, d⟩
    ext <;> dsimp
    · calc
        ((k : ZMod (2 * k + 1)) + 1) * (s + d) + ((k : ZMod (2 * k + 1)) + 1) * (s - d)
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * s := by ring
        _ = s := by rw [rb_inv_two k, one_mul]
    · calc
        ((k : ZMod (2 * k + 1)) + 1) * (s + d) - ((k : ZMod (2 * k + 1)) + 1) * (s - d)
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * d := by ring
        _ = d := by rw [rb_inv_two k, one_mul]

private lemma rookBishopColor_symm {k : ℕ} (u v : RookBishopVertex k) :
    rookBishopColor v u = rookBishopColor u v := by
  unfold rookBishopColor
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    have h1 : (v.1 = u.1 ∨ v.2 = u.2) ↔ (u.1 = v.1 ∨ u.2 = v.2) := by simp [eq_comm]
    have h2 : (v.1 + v.2 = u.1 + u.2 ∨ v.1 - v.2 = u.1 - u.2) ↔
        (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by simp [eq_comm]
    simp only [huv, hvu, h1, h2]

private lemma rookBishopColor_sub_right {k : ℕ} (u v d : RookBishopVertex k) :
    rookBishopColor (u - d) (v - d) = rookBishopColor u v := by
  unfold rookBishopColor
  have h0 : u - d = v - d ↔ u = v := sub_left_inj
  have h1 : ((u - d).1 = (v - d).1 ∨ (u - d).2 = (v - d).2) ↔ (u.1 = v.1 ∨ u.2 = v.2) := by
    simp only [Prod.fst_sub, Prod.snd_sub, sub_left_inj]
  have h2 : ((u - d).1 + (u - d).2 = (v - d).1 + (v - d).2 ∨
      (u - d).1 - (u - d).2 = (v - d).1 - (v - d).2) ↔
      (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by
    simp only [Prod.fst_sub, Prod.snd_sub]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  simp only [h0, h1, h2]

private lemma rookBishopColor_swap {k : ℕ} (u v : RookBishopVertex k) :
    rookBishopColor u.swap v.swap = rookBishopColor u v := by
  unfold rookBishopColor
  have h0 : u.swap = v.swap ↔ u = v := (Equiv.prodComm _ _).injective.eq_iff
  have h1 : (u.swap.1 = v.swap.1 ∨ u.swap.2 = v.swap.2) ↔ (u.1 = v.1 ∨ u.2 = v.2) := or_comm
  have h2 : (u.swap.1 + u.swap.2 = v.swap.1 + v.swap.2 ∨
      u.swap.1 - u.swap.2 = v.swap.1 - v.swap.2) ↔
      (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by
    dsimp only [Prod.swap]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination -h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination -h)
  simp only [h0, h1, h2]

private lemma rookBishopColor_rot {k : ℕ} (u v : RookBishopVertex k) :
    rookBishopColor (rbRotEquiv k u) (rbRotEquiv k v) = rbSwapColor (rookBishopColor u v) := by
  have h0 : rbRotEquiv k u = rbRotEquiv k v ↔ u = v := (rbRotEquiv k).injective.eq_iff
  have h1 : ((rbRotEquiv k u).1 = (rbRotEquiv k v).1 ∨
      (rbRotEquiv k u).2 = (rbRotEquiv k v).2) ↔
      (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := Iff.rfl
  have h2 : ((rbRotEquiv k u).1 + (rbRotEquiv k u).2 = (rbRotEquiv k v).1 + (rbRotEquiv k v).2 ∨
      (rbRotEquiv k u).1 - (rbRotEquiv k u).2 = (rbRotEquiv k v).1 - (rbRotEquiv k v).2) ↔
      (u.1 = v.1 ∨ u.2 = v.2) := by
    dsimp [rbRotEquiv]
    constructor
    · rintro (h | h)
      · left
        have : 2 * (u.1 - v.1) = 0 := by linear_combination h
        exact sub_eq_zero.1 (rb_two_mul_eq_zero this)
      · right
        have : 2 * (u.2 - v.2) = 0 := by linear_combination h
        exact sub_eq_zero.1 (rb_two_mul_eq_zero this)
    · rintro (h | h)
      · exact Or.inl (by linear_combination 2 * h)
      · exact Or.inr (by linear_combination 2 * h)
  unfold rookBishopColor
  by_cases huv : u = v
  · simp [huv, rbSwapColor]
  · have hrotNe : rbRotEquiv k u ≠ rbRotEquiv k v := mt h0.1 huv
    by_cases hR : u.1 = v.1 ∨ u.2 = v.2
    · have hnB := rb_rook_bishop_disj huv hR
      simp [huv, hrotNe, h1, h2, hR, hnB, rbSwapColor]
    · by_cases hB : u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2
      · simp [huv, hrotNe, h1, hR, hB, rbSwapColor]
      · simp [huv, hrotNe, h1, h2, hR, hB, rbSwapColor]

private def rbCount {k : ℕ} (u v : RookBishopVertex k) (i j : Fin 4) : ℕ :=
  (Finset.univ.filter (fun w => rookBishopColor u w = i ∧ rookBishopColor w v = j)).card

private lemma rbCount_sub {k : ℕ} (u v : RookBishopVertex k) (i j : Fin 4) :
    rbCount u v i j = rbCount 0 (v - u) i j := by
  unfold rbCount
  refine Finset.card_bij (fun w _ => w - u) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    have h1 := rookBishopColor_sub_right u w u
    rw [sub_self] at h1
    have h2 := rookBishopColor_sub_right w v u
    exact ⟨Finset.mem_univ _, h1.trans hw.2.1, h2.trans hw.2.2⟩
  · intro w₁ _ w₂ _ hEq
    exact sub_left_inj.1 hEq
  · intro z hz
    refine ⟨z + u, ?_, add_sub_cancel_right z u⟩
    rw [Finset.mem_filter] at hz ⊢
    have h1 := rookBishopColor_sub_right u (z + u) u
    rw [sub_self, add_sub_cancel_right] at h1
    have h2 := rookBishopColor_sub_right (z + u) v u
    rw [add_sub_cancel_right] at h2
    exact ⟨Finset.mem_univ _, h1.symm.trans hz.2.1, h2.symm.trans hz.2.2⟩

private lemma rbCount_zero_comm {k : ℕ} (v : RookBishopVertex k) (i j : Fin 4) :
    rbCount 0 v j i = rbCount 0 v i j := by
  have hSubSymm : ∀ x : RookBishopVertex k,
      rookBishopColor 0 (v - x) = rookBishopColor x v ∧
      rookBishopColor (v - x) v = rookBishopColor 0 x := by
    intro x
    refine ⟨?_, ?_⟩
    · have h := rookBishopColor_sub_right x v x
      rwa [sub_self] at h
    · rw [rookBishopColor_symm v (v - x)]
      have h := rookBishopColor_sub_right v (v - x) (v - x)
      rw [sub_sub_cancel, sub_self, rookBishopColor_symm 0 x] at h
      exact h.symm
  unfold rbCount
  refine Finset.card_bij (fun w _ => v - w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, (hSubSymm w).1.trans hw.2.2, (hSubSymm w).2.trans hw.2.1⟩
  · intro w₁ _ w₂ _ hEq
    exact sub_right_inj.1 hEq
  · intro z hz
    refine ⟨v - z, ?_, sub_sub_cancel v z⟩
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, (hSubSymm z).1.trans hz.2.2, (hSubSymm z).2.trans hz.2.1⟩

private lemma rbCount_zero_swap {k : ℕ} (v : RookBishopVertex k) (i j : Fin 4) :
    rbCount 0 v.swap i j = rbCount 0 v i j := by
  have h0 : (0 : RookBishopVertex k).swap = 0 := rfl
  unfold rbCount
  refine Finset.card_bij (fun w _ => w.swap) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    have h1 := rookBishopColor_swap (0 : RookBishopVertex k) w.swap
    rw [h0, Prod.swap_swap] at h1
    have h2 := rookBishopColor_swap w.swap v
    rw [Prod.swap_swap] at h2
    exact ⟨Finset.mem_univ _, h1.symm.trans hw.2.1, h2.symm.trans hw.2.2⟩
  · intro w₁ _ w₂ _ hEq
    exact (Equiv.prodComm _ _).injective hEq
  · intro z hz
    refine ⟨z.swap, ?_, Prod.swap_swap z⟩
    rw [Finset.mem_filter] at hz ⊢
    have h1 := rookBishopColor_swap (0 : RookBishopVertex k) z
    rw [h0] at h1
    have h2 := rookBishopColor_swap z v
    exact ⟨Finset.mem_univ _, h1.trans hz.2.1, h2.trans hz.2.2⟩

private lemma rbCount_zero_rot {k : ℕ} (v : RookBishopVertex k) (i j : Fin 4) :
    rbCount 0 (rbRotEquiv k v) (rbSwapColor i) (rbSwapColor j) = rbCount 0 v i j := by
  have hSwapInj : Function.Injective rbSwapColor := by
    intro a b h
    fin_cases a <;> fin_cases b <;> cases h <;> rfl
  have hRot0 : rbRotEquiv k 0 = 0 := by ext <;> simp [rbRotEquiv]
  unfold rbCount
  refine Finset.card_bij (fun w _ => (rbRotEquiv k).symm w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    have h1 := rookBishopColor_rot (0 : RookBishopVertex k) ((rbRotEquiv k).symm w)
    rw [hRot0, Equiv.apply_symm_apply] at h1
    have h2 := rookBishopColor_rot ((rbRotEquiv k).symm w) v
    rw [Equiv.apply_symm_apply] at h2
    exact ⟨Finset.mem_univ _, hSwapInj (h1.symm.trans hw.2.1), hSwapInj (h2.symm.trans hw.2.2)⟩
  · intro w₁ _ w₂ _ hEq
    exact (rbRotEquiv k).symm.injective hEq
  · intro z hz
    refine ⟨rbRotEquiv k z, ?_, (rbRotEquiv k).symm_apply_apply z⟩
    rw [Finset.mem_filter] at hz ⊢
    have h1 := rookBishopColor_rot (0 : RookBishopVertex k) z
    rw [hRot0] at h1
    have h2 := rookBishopColor_rot z v
    exact ⟨Finset.mem_univ _, h1.trans (congrArg rbSwapColor hz.2.1),
      h2.trans (congrArg rbSwapColor hz.2.2)⟩

private lemma rbCount_sum_right {k : ℕ} (v : RookBishopVertex k) (i : Fin 4) :
    rbCount 0 v i 0 + rbCount 0 v i 1 + rbCount 0 v i 2 + rbCount 0 v i 3 =
      (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = i)).card := by
  have hEq : Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = i) =
      (Finset.univ : Finset (Fin 4)).biUnion (fun j =>
        Finset.univ.filter (fun w => rookBishopColor 0 w = i ∧ rookBishopColor w v = j)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, exists_eq_right']
  have hDisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
      (fun j => Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = i ∧ rookBishopColor w v = j)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Finset.mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  rw [hEq, Finset.card_biUnion hDisj, Fin.sum_univ_four]
  rfl

private lemma rbFiber0_card {k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = i)).card =
      rookBishopP k 0 i i := by
  have h0 : (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 0)).card = 1 := by
    have hEq : Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 0) = {0} := by
      ext w
      rw [Finset.mem_filter, Finset.mem_singleton, rookBishopColor_eq_zero_iff]
      simp [eq_comm]
    rw [hEq, Finset.card_singleton]
  have h1 : (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 1)).card = 4 * k := by
    let S₁ : Finset (RookBishopVertex k) :=
      ((Finset.univ : Finset (ZMod (2 * k + 1))).erase 0).map
        ⟨fun x => (x, 0), fun _ _ h => (Prod.mk.inj h).1⟩
    let S₂ : Finset (RookBishopVertex k) :=
      ((Finset.univ : Finset (ZMod (2 * k + 1))).erase 0).map
        ⟨fun y => (0, y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hEq : Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 1) =
        S₁ ∪ S₂ := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_union, rookBishopColor_eq_one_iff]
      simp only [S₁, S₂, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_erase,
        and_true, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨hne, hx | hy⟩
        · right
          have hy : y ≠ 0 := fun h => hne (Prod.ext hx h.symm)
          exact ⟨y, hy, Prod.ext hx rfl⟩
        · left
          have hx : x ≠ 0 := fun h => hne (Prod.ext h.symm hy)
          exact ⟨x, hx, Prod.ext rfl hy⟩
      · rintro (⟨a, ha, hEqP⟩ | ⟨a, ha, hEqP⟩)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨fun h => ha (Prod.mk.inj h).1.symm, Or.inr rfl⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨fun h => ha (Prod.mk.inj h).2.symm, Or.inl rfl⟩
    have hDisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true] at hp₁ hp₂
      rcases hp₁ with ⟨x, hx, rfl⟩
      rcases hp₂ with ⟨_, _, hEqP⟩
      exact hx (Prod.mk.inj hEqP).1.symm
    rw [hEq, Finset.card_union_of_disjoint hDisj]
    simp only [S₁, S₂, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    omega
  have h2 : (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 2)).card = 4 * k := by
    have hRot0 : rbRotEquiv k 0 = 0 := by ext <;> simp [rbRotEquiv]
    have hBij : (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 2)).card =
        (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 1)).card := by
      refine Finset.card_bij (fun w _ => rbRotEquiv k w) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        have hr := rookBishopColor_rot (0 : RookBishopVertex k) w
        rw [hRot0, hw.2] at hr
        exact ⟨Finset.mem_univ _, hr⟩
      · intro w₁ _ w₂ _ hEq
        exact (rbRotEquiv k).injective hEq
      · intro z hz
        refine ⟨(rbRotEquiv k).symm z, ?_, (rbRotEquiv k).apply_symm_apply z⟩
        rw [Finset.mem_filter] at hz ⊢
        have hr := rookBishopColor_rot (0 : RookBishopVertex k) ((rbRotEquiv k).symm z)
        rw [hRot0, Equiv.apply_symm_apply, hz.2] at hr
        refine ⟨Finset.mem_univ _, ?_⟩
        generalize rookBishopColor 0 ((rbRotEquiv k).symm z) = c at hr
        fin_cases c <;> first | rfl | cases hr
    rw [hBij, h1]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hUniv : (Finset.univ : Finset (RookBishopVertex k)).card =
        ∑ j : Fin 4, (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = j)).card := by
      have hPart : (Finset.univ : Finset (RookBishopVertex k)) =
          (Finset.univ : Finset (Fin 4)).biUnion
            (fun j => Finset.univ.filter (fun w => rookBishopColor 0 w = j)) := by
        ext w; simp [Finset.mem_filter]
      have hDisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
          (fun j => Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = j)) := by
        intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rw [Finset.mem_filter] at hw₁ hw₂
        exact hne (hw₁.2.symm.trans hw₂.2)
      nth_rw 1 [hPart]
      exact Finset.card_biUnion hDisj
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fin.sum_univ_four] at hUniv
    change (2 * k + 1) * (2 * k + 1) = _ at hUniv
    rw [h0, h1, h2] at hUniv
    change (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 3)).card =
      rookBishopP k 0 3 3
    simp [rookBishopP]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hSub : m + 1 - 1 = m := by omega
    rw [hSub]
    nlinarith

private lemma rbCount_zero_left {k : ℕ} (v : RookBishopVertex k) (j : Fin 4) :
    rbCount 0 v 0 j = if rookBishopColor 0 v = j then 1 else 0 := by
  unfold rbCount
  by_cases hj : rookBishopColor 0 v = j
  · have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 0 ∧ rookBishopColor w v = j) = {0} := by
      ext w
      rw [Finset.mem_filter, Finset.mem_singleton, rookBishopColor_eq_zero_iff]
      constructor
      · rintro ⟨_, hw, _⟩; exact hw.symm
      · rintro rfl; exact ⟨Finset.mem_univ _, rfl, hj⟩
    simp only [hj, ↓reduceIte, hEq, Finset.card_singleton]
  · have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 0 ∧ rookBishopColor w v = j) = ∅ := by
      ext w
      rw [Finset.mem_filter, rookBishopColor_eq_zero_iff]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro _ hw
      subst hw
      exact hj
    simp only [hj, ↓reduceIte, hEq, Finset.card_empty]

private lemma rbCount_horiz {k : ℕ} (hk : 2 ≤ k) {a : ZMod (2 * k + 1)} (ha : a ≠ 0)
    (i j : Fin 4) :
    rbCount 0 (a, 0) i j = rookBishopP k 1 i j := by
  have hk1 : 1 ≤ k := by omega
  have hColV : rookBishopColor (0 : RookBishopVertex k) (a, 0) = 1 :=
    rookBishopColor_eq_one_iff.2 ⟨fun h => ha (Prod.mk.inj h).1.symm, Or.inr rfl⟩
  have h0j : ∀ d : Fin 4, rbCount 0 (a, 0) 0 d = if 1 = d then 1 else 0 := by
    intro d; rw [rbCount_zero_left, hColV]
  have hi0 : ∀ d : Fin 4, rbCount 0 (a, 0) d 0 = if 1 = d then 1 else 0 := by
    intro d; rw [← rbCount_zero_comm, h0j]
  have h11 : rbCount 0 (a, 0) 1 1 = 2 * k - 1 := by
    unfold rbCount
    let S : Finset (RookBishopVertex k) :=
      (((Finset.univ : Finset (ZMod (2 * k + 1))).erase 0).erase a).map
        ⟨fun x => (x, 0), fun _ _ h => (Prod.mk.inj h).1⟩
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 1 ∧ rookBishopColor w (a, 0) = 1) = S := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, rookBishopColor_eq_one_iff, rookBishopColor_eq_one_iff]
      simp only [S, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_erase,
        and_true, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨hne0, hx0 | hy0⟩, ⟨hnea, hxa | hya⟩⟩
        · exact False.elim (ha (hx0.trans hxa).symm)
        · exact False.elim (hne0 (Prod.ext hx0 hya.symm))
        · exact False.elim (hnea (Prod.ext hxa hy0.symm))
        · refine ⟨x, ⟨fun h => hnea (Prod.ext h hya), fun h => hne0 (Prod.ext h.symm hy0)⟩,
            Prod.ext rfl hy0⟩
      · rintro ⟨z, ⟨hza, hz0⟩, hEqP⟩
        rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
        exact ⟨⟨fun h => hz0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩,
          ⟨fun h => hza (Prod.mk.inj h).1, Or.inr rfl⟩⟩
    have haMem : a ∈ (Finset.univ : Finset (ZMod (2 * k + 1))).erase 0 :=
      Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩
    rw [hEq]
    simp only [S, Finset.card_map, Finset.card_erase_of_mem haMem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have h12 : rbCount 0 (a, 0) 1 2 = 2 := by
    unfold rbCount
    have hNeNeg : (0, a) ≠ ((0, -a) : RookBishopVertex k) := by
      intro h
      have hEq : a = -a := (Prod.mk.inj h).2
      have h2a : 2 * a = 0 := by linear_combination hEq
      exact ha (rb_two_mul_eq_zero h2a)
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 1 ∧ rookBishopColor w (a, 0) = 2) =
        {(0, a), (0, -a)} := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        rookBishopColor_eq_one_iff, rookBishopColor_eq_two_iff]
      simp only [Finset.mem_univ, true_and, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨_, hx0 | hy0⟩, ⟨hnea, hs | hd⟩⟩
        · have hx : x = 0 := hx0.symm
          subst hx
          left
          exact Prod.ext rfl (by linear_combination hs)
        · have hx : x = 0 := hx0.symm
          subst hx
          right
          exact Prod.ext rfl (by linear_combination -hd)
        · have hy : y = 0 := hy0.symm
          subst hy
          exact False.elim (rb_rook_bishop_disj hnea (Or.inr rfl) (Or.inl hs))
        · have hy : y = 0 := hy0.symm
          subst hy
          exact False.elim (rb_rook_bishop_disj hnea (Or.inr rfl) (Or.inr hd))
      · rintro (hEqP | hEqP)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          refine ⟨⟨fun h => ha (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha (Prod.mk.inj h).2, Or.inl (by ring)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          have hna : -a ≠ 0 := neg_ne_zero.2 ha
          refine ⟨⟨fun h => hna (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha (Prod.mk.inj h).1.symm, Or.inr (by ring)⟩⟩
    rw [hEq, Finset.card_pair hNeNeg]
  have h21 : rbCount 0 (a, 0) 2 1 = 2 := (rbCount_zero_comm (a, 0) 1 2).trans h12
  have h22 : rbCount 0 (a, 0) 2 2 = 2 := by
    unfold rbCount
    let h : ZMod (2 * k + 1) := ((k : ZMod (2 * k + 1)) + 1) * a
    have h2h : 2 * h = a := by
      dsimp [h]
      calc
        2 * (((k : ZMod (2 * k + 1)) + 1) * a)
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * a := by ring
        _ = a := by rw [rb_inv_two k, one_mul]
    have hh0 : h ≠ 0 := fun h0 => ha (by rw [← h2h, h0, mul_zero])
    have hha : h ≠ a := fun hEq => hh0 (by linear_combination h2h - hEq)
    have hNeNeg : (h, h) ≠ ((h, -h) : RookBishopVertex k) := by
      intro hEq
      have : 2 * h = 0 := by linear_combination (Prod.mk.inj hEq).2
      exact ha (h2h.symm.trans this)
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 2 ∧ rookBishopColor w (a, 0) = 2) =
        {(h, h), (h, -h)} := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        rookBishopColor_eq_two_iff, rookBishopColor_eq_two_iff]
      simp only [Finset.mem_univ, true_and, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨_, hs0 | hd0⟩, ⟨_, hsa | hda⟩⟩
        · exact False.elim (ha (by linear_combination -hsa - hs0))
        · right
          have hx2 : 2 * x = 2 * h := by linear_combination hda - hs0 - h2h
          have hx : x = h := sub_eq_zero.1 (rb_two_mul_eq_zero (by linear_combination hx2))
          exact Prod.ext hx (by linear_combination -hs0 - hx)
        · left
          have hx2 : 2 * x = 2 * h := by linear_combination hsa - hd0 - h2h
          have hx : x = h := sub_eq_zero.1 (rb_two_mul_eq_zero (by linear_combination hx2))
          exact Prod.ext hx (by linear_combination hx + hd0)
        · exact False.elim (ha (by linear_combination -hda - hd0))
      · rintro (hEqP | hEqP)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          refine ⟨⟨fun h0 => hh0 (Prod.mk.inj h0).1.symm, Or.inr (by ring)⟩,
            ⟨fun h0 => hha (Prod.mk.inj h0).1, Or.inl (by linear_combination h2h)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          refine ⟨⟨fun h0 => hh0 (Prod.mk.inj h0).1.symm, Or.inl (by ring)⟩,
            ⟨fun h0 => hha (Prod.mk.inj h0).1, Or.inr (by linear_combination h2h)⟩⟩
    rw [hEq, Finset.card_pair hNeNeg]
  have h13 : rbCount 0 (a, 0) 1 3 = 2 * k - 2 := by
    have hSum := rbCount_sum_right (a, 0) 1
    rw [rbFiber0_card hk1 1, hi0 1, h11, h12] at hSum
    simp [rookBishopP] at hSum
    omega
  have h31 : rbCount 0 (a, 0) 3 1 = 2 * k - 2 := (rbCount_zero_comm (a, 0) 1 3).trans h13
  have h23 : rbCount 0 (a, 0) 2 3 = 4 * k - 4 := by
    have hSum := rbCount_sum_right (a, 0) 2
    rw [rbFiber0_card hk1 2, hi0 2, h21, h22] at hSum
    simp [rookBishopP] at hSum
    omega
  have h32 : rbCount 0 (a, 0) 3 2 = 4 * k - 4 := (rbCount_zero_comm (a, 0) 2 3).trans h23
  have h33 : rbCount 0 (a, 0) 3 3 = (2 * k - 2) * (2 * k - 3) := by
    have hSum := rbCount_sum_right (a, 0) 3
    rw [rbFiber0_card hk1 3, hi0 3, h31, h32] at hSum
    simp [rookBishopP] at hSum
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hs1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
    have hs2 : 4 * (m + 2) - 4 = 4 * m + 4 := by omega
    have hs3 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
    have hs4 : m + 2 - 1 = m + 1 := by omega
    rw [hs1, hs2, hs4] at hSum
    rw [hs1, hs3]
    nlinarith
  fin_cases i <;> fin_cases j
  · exact h0j 0
  · exact h0j 1
  · exact h0j 2
  · exact h0j 3
  · exact hi0 1
  · exact h11
  · exact h12
  · exact h13
  · exact hi0 2
  · exact h21
  · exact h22
  · exact h23
  · exact hi0 3
  · exact h31
  · exact h32
  · exact h33

private lemma rbCount_dom {k : ℕ} (hk : 2 ≤ k) {v : RookBishopVertex k}
    (hv : rookBishopColor 0 v = 3) (i j : Fin 4) :
    rbCount 0 v i j = rookBishopP k 3 i j := by
  have hk1 : 1 ≤ k := by omega
  have h0j : ∀ d : Fin 4, rbCount 0 v 0 d = if 3 = d then 1 else 0 := by
    intro d; rw [rbCount_zero_left, hv]
  have hi0 : ∀ d : Fin 4, rbCount 0 v d 0 = if 3 = d then 1 else 0 := by
    intro d; rw [← rbCount_zero_comm, h0j]
  have h11_gen : ∀ z : RookBishopVertex k, rookBishopColor 0 z = 3 → rbCount 0 z 1 1 = 2 := by
    rintro ⟨a, b⟩ hab
    have hcond := rookBishopColor_eq_three_iff.1 hab
    rcases hcond with ⟨ha, hb, _, _⟩
    have ha0 : a ≠ 0 := Ne.symm ha
    have hb0 : b ≠ 0 := Ne.symm hb
    have hNe : ((0, b) : RookBishopVertex k) ≠ (a, 0) := fun h => ha0 (Prod.mk.inj h).1.symm
    unfold rbCount
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 1 ∧ rookBishopColor w (a, b) = 1) =
        {(0, b), (a, 0)} := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        rookBishopColor_eq_one_iff, rookBishopColor_eq_one_iff]
      simp only [Finset.mem_univ, true_and, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨_, hx0 | hy0⟩, ⟨_, hxa | hyb⟩⟩
        · exact False.elim (ha0 (hxa.symm.trans hx0.symm))
        · left; exact Prod.ext hx0.symm hyb
        · right; exact Prod.ext hxa hy0.symm
        · exact False.elim (hb0 (hyb.symm.trans hy0.symm))
      · rintro (hEqP | hEqP)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hb0 (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => ha0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩,
            ⟨fun h => hb0 (Prod.mk.inj h).2.symm, Or.inl rfl⟩⟩
    rw [hEq, Finset.card_pair hNe]
  have h11 : rbCount 0 v 1 1 = 2 := h11_gen v hv
  have h22 : rbCount 0 v 2 2 = 2 := by
    have hRot0 : rbRotEquiv k 0 = 0 := by ext <;> simp [rbRotEquiv]
    have hvRot : rookBishopColor 0 (rbRotEquiv k v) = 3 := by
      have hr := rookBishopColor_rot (0 : RookBishopVertex k) v
      rw [hRot0, hv] at hr
      exact hr
    have hEqRot := rbCount_zero_rot v 2 2
    dsimp [rbSwapColor] at hEqRot
    exact hEqRot.symm.trans (h11_gen (rbRotEquiv k v) hvRot)
  have h12 : rbCount 0 v 1 2 = 4 := by
    rcases v with ⟨a, b⟩
    rcases rookBishopColor_eq_three_iff.1 hv with ⟨ha, hb, hs, hd⟩
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero] at ha hb hs hd
    have ha0 : a ≠ 0 := Ne.symm ha
    have hb0 : b ≠ 0 := Ne.symm hb
    have hs0 : a + b ≠ 0 := Ne.symm hs
    have hd0 : a - b ≠ 0 := Ne.symm hd
    have hba0 : b - a ≠ 0 := fun h => hd0 (by linear_combination -h)
    unfold rbCount
    let p₁ : RookBishopVertex k := (0, a + b)
    let p₂ : RookBishopVertex k := (0, b - a)
    let p₃ : RookBishopVertex k := (a + b, 0)
    let p₄ : RookBishopVertex k := (a - b, 0)
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 1 ∧ rookBishopColor w (a, b) = 2) =
        {p₁, p₂, p₃, p₄} := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, rookBishopColor_eq_one_iff, rookBishopColor_eq_two_iff]
      simp only [p₁, p₂, p₃, p₄, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨_, hx0 | hy0⟩, ⟨_, habs | habd⟩⟩
        · have hx : x = 0 := hx0.symm
          subst hx
          exact Or.inl (Prod.ext rfl (by linear_combination habs))
        · have hx : x = 0 := hx0.symm
          subst hx
          exact Or.inr (Or.inl (Prod.ext rfl (by linear_combination -habd)))
        · have hy : y = 0 := hy0.symm
          subst hy
          exact Or.inr (Or.inr (Or.inl (Prod.ext (by linear_combination habs) rfl)))
        · have hy : y = 0 := hy0.symm
          subst hy
          exact Or.inr (Or.inr (Or.inr (Prod.ext (by linear_combination habd) rfl)))
      · rintro (hEqP | hEqP | hEqP | hEqP)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hs0 (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha0 (Prod.mk.inj h).1.symm, Or.inl (by ring)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hba0 (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha0 (Prod.mk.inj h).1.symm, Or.inr (by ring)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hs0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩,
            ⟨fun h => hb0 (Prod.mk.inj h).2.symm, Or.inl (by ring)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hd0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩,
            ⟨fun h => hb0 (Prod.mk.inj h).2.symm, Or.inr (by ring)⟩⟩
    have hn12 : p₁ ≠ p₂ := fun h => ha0 (rb_two_mul_eq_zero (by linear_combination (Prod.mk.inj h).2))
    have hn13 : p₁ ≠ p₃ := fun h => hs0 (Prod.mk.inj h).1.symm
    have hn14 : p₁ ≠ p₄ := fun h => hd0 (Prod.mk.inj h).1.symm
    have hn23 : p₂ ≠ p₃ := fun h => hs0 (Prod.mk.inj h).1.symm
    have hn24 : p₂ ≠ p₄ := fun h => hd0 (Prod.mk.inj h).1.symm
    have hn34 : p₃ ≠ p₄ := fun h => hb0 (rb_two_mul_eq_zero (by linear_combination (Prod.mk.inj h).1))
    rw [hEq]
    have hm1 : p₁ ∉ ({p₂, p₃, p₄} : Finset _) := by simp [hn12, hn13, hn14]
    have hm2 : p₂ ∉ ({p₃, p₄} : Finset _) := by simp [hn23, hn24]
    rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2, Finset.card_pair hn34]
  have h21 : rbCount 0 v 2 1 = 4 := (rbCount_zero_comm v 1 2).trans h12
  have h13 : rbCount 0 v 1 3 = 4 * k - 6 := by
    have hSum := rbCount_sum_right v 1
    rw [rbFiber0_card hk1 1, hi0 1, h11, h12] at hSum
    simp [rookBishopP] at hSum
    omega
  have h31 : rbCount 0 v 3 1 = 4 * k - 6 := (rbCount_zero_comm v 1 3).trans h13
  have h23 : rbCount 0 v 2 3 = 4 * k - 6 := by
    have hSum := rbCount_sum_right v 2
    rw [rbFiber0_card hk1 2, hi0 2, h21, h22] at hSum
    simp [rookBishopP] at hSum
    omega
  have h32 : rbCount 0 v 3 2 = 4 * k - 6 := (rbCount_zero_comm v 2 3).trans h23
  have h33 : rbCount 0 v 3 3 = 4 * k * (k - 1) - (8 * k - 11) := by
    have hSum := rbCount_sum_right v 3
    rw [rbFiber0_card hk1 3, hi0 3, h31, h32] at hSum
    simp [rookBishopP] at hSum
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hs1 : m + 2 - 1 = m + 1 := by omega
    have hs2 : 4 * (m + 2) - 6 = 4 * m + 2 := by omega
    have hs3 : 8 * (m + 2) - 11 = 8 * m + 5 := by omega
    rw [hs1, hs2] at hSum
    rw [hs1, hs3]
    omega
  fin_cases i <;> fin_cases j
  · exact h0j 0
  · exact h0j 1
  · exact h0j 2
  · exact h0j 3
  · exact hi0 1
  · exact h11
  · exact h12
  · exact h13
  · exact hi0 2
  · exact h21
  · exact h22
  · exact h23
  · exact hi0 3
  · exact h31
  · exact h32
  · exact h33

private lemma rbCount_eq_rookBishopP {k : ℕ} (hk : 2 ≤ k)
    (u v : RookBishopVertex k) (i j : Fin 4) :
    rbCount u v i j = rookBishopP k (rookBishopColor u v) i j := by
  have hColSub : rookBishopColor 0 (v - u) = rookBishopColor u v := by
    have h := rookBishopColor_sub_right u v u
    rwa [sub_self] at h
  rw [rbCount_sub u v i j, ← hColSub]
  generalize hzDef : v - u = z
  generalize hc : rookBishopColor 0 z = c
  fin_cases c
  · have hz : z = 0 := (rookBishopColor_eq_zero_iff.1 hc).symm
    subst hz
    by_cases hij : i = j
    · subst hij
      have hEq : Finset.univ.filter
          (fun w : RookBishopVertex k => rookBishopColor 0 w = i ∧ rookBishopColor w 0 = i) =
          Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = i) := by
        ext w
        rw [Finset.mem_filter, Finset.mem_filter, rookBishopColor_symm w 0, and_self]
      change (Finset.univ.filter _).card = rookBishopP k 0 i i
      rw [hEq, rbFiber0_card (by omega) i]
    · have hEq : Finset.univ.filter
          (fun w : RookBishopVertex k => rookBishopColor 0 w = i ∧ rookBishopColor w 0 = j) = ∅ := by
        ext w
        rw [Finset.mem_filter, rookBishopColor_symm w 0]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro _ hi hj
        exact hij (hi.symm.trans hj)
      change (Finset.univ.filter _).card = rookBishopP k 0 i j
      rw [hEq, Finset.card_empty]
      fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
  · rcases rookBishopColor_eq_one_iff.1 hc with ⟨hne0, hx0 | hy0⟩
    · have hz2 : z.2 ≠ 0 := fun h => hne0 (Prod.ext hx0 h.symm)
      have hSwapEq : z.swap = (z.2, 0) := Prod.ext rfl hx0.symm
      rw [← rbCount_zero_swap z i j, hSwapEq]
      exact rbCount_horiz hk hz2 i j
    · have hz1 : z.1 ≠ 0 := fun h => hne0 (Prod.ext h.symm hy0)
      have hzEq : z = (z.1, 0) := Prod.ext rfl hy0.symm
      rw [hzEq]
      exact rbCount_horiz hk hz1 i j
  · have hRot0 : rbRotEquiv k 0 = 0 := by ext <;> simp [rbRotEquiv]
    have hcRot : rookBishopColor 0 (rbRotEquiv k z) = 1 := by
      have hr := rookBishopColor_rot (0 : RookBishopVertex k) z
      rw [hRot0, hc] at hr
      exact hr
    have hP2 : rookBishopP k 2 i j = rookBishopP k 1 (rbSwapColor i) (rbSwapColor j) := by
      fin_cases i <;> fin_cases j <;> rfl
    change rbCount 0 z i j = rookBishopP k 2 i j
    rw [← rbCount_zero_rot z i j, hP2]
    rcases rookBishopColor_eq_one_iff.1 hcRot with ⟨hne0, hx0 | hy0⟩
    · have hz2 : (rbRotEquiv k z).2 ≠ 0 := fun h => hne0 (Prod.ext hx0 h.symm)
      have hSwapEq : (rbRotEquiv k z).swap = ((rbRotEquiv k z).2, 0) := Prod.ext rfl hx0.symm
      rw [← rbCount_zero_swap (rbRotEquiv k z), hSwapEq]
      exact rbCount_horiz hk hz2 (rbSwapColor i) (rbSwapColor j)
    · have hz1 : (rbRotEquiv k z).1 ≠ 0 := fun h => hne0 (Prod.ext h.symm hy0)
      have hzEq : rbRotEquiv k z = ((rbRotEquiv k z).1, 0) := Prod.ext rfl hy0.symm
      rw [hzEq]
      exact rbCount_horiz hk hz1 (rbSwapColor i) (rbSwapColor j)
  · exact rbCount_dom hk hc i j

/-- Explicit rank-4 (`|C| = 4`, two symmetric nondominant colors `J = {1, 2}`) primitive
coherent configuration on `(ℤ / (2k + 1)ℤ)²` for every `k ≥ 2` (`|V| = (2k + 1)²`). -/
def rookBishopPCC (k : ℕ) (hk : 2 ≤ k) :
    PrimitiveCoherentConfig (RookBishopVertex k) (Fin 4) where
  color := rookBishopColor
  diagColor := 0
  color_diag_iff _ _ := by exact rookBishopColor_eq_zero_iff
  transpose := id
  color_symm u v := by exact rookBishopColor_symm u v
  color_surj e := by
    have h10 : (1 : ZMod (2 * k + 1)) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
      omega
    have h20 : (2 : ZMod (2 * k + 1)) ≠ 0 :=
      fun h => h10 (rb_two_mul_eq_zero (by simpa using h))
    have h30 : (3 : ZMod (2 * k + 1)) ≠ 0 := by
      intro h
      have hcast : ((3 : ℕ) : ZMod (2 * k + 1)) = 0 := by norm_num; exact h
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    fin_cases e
    · exact ⟨0, 0, rookBishopColor_eq_zero_iff.2 rfl⟩
    · exact ⟨0, (1, 0), rookBishopColor_eq_one_iff.2
        ⟨fun h => h10 (Prod.mk.inj h).1.symm, Or.inr rfl⟩⟩
    · exact ⟨0, (1, 1), rookBishopColor_eq_two_iff.2
        ⟨fun h => h10 (Prod.mk.inj h).1.symm, Or.inr (by simp)⟩⟩
    · refine ⟨0, (1, 2), rookBishopColor_eq_three_iff.2 ?_⟩
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero]
      refine ⟨Ne.symm h10, Ne.symm h20, ?_, ?_⟩
      · intro h; exact h30 (by linear_combination -h)
      · intro h; exact h10 (by linear_combination h)
  p := rookBishopP k
  coherent {u v i} j l huv := by
    rw [← huv]
    exact rbCount_eq_rookBishopP hk u v j l
  rank_ge_three := by decide
  primitive e he u v := by
    have hRookConn : ∀ a b : RookBishopVertex k,
        Relation.ReflTransGen (fun x y => rookBishopColor x y = 1) a b := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      have hStep1 : Relation.ReflTransGen (fun x y => rookBishopColor x y = 1) (x₁, y₁) (x₂, y₁) := by
        by_cases hx : x₁ = x₂
        · subst hx; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single
            (rookBishopColor_eq_one_iff.2 ⟨fun h => hx (Prod.mk.inj h).1, Or.inr rfl⟩)
      have hStep2 : Relation.ReflTransGen (fun x y => rookBishopColor x y = 1) (x₂, y₁) (x₂, y₂) := by
        by_cases hy : y₁ = y₂
        · subst hy; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single
            (rookBishopColor_eq_one_iff.2 ⟨fun h => hy (Prod.mk.inj h).2, Or.inl rfl⟩)
      exact hStep1.trans hStep2
    fin_cases e
    · exact False.elim (he rfl)
    · exact hRookConn u v
    · have hPull : ∀ {a b : RookBishopVertex k},
          Relation.ReflTransGen (fun x y => rookBishopColor x y = 1) a b →
          Relation.ReflTransGen (fun x y => rookBishopColor x y = 2)
            ((rbRotEquiv k).symm a) ((rbRotEquiv k).symm b) := by
        intro a b hRel
        induction hRel with
        | refl => exact Relation.ReflTransGen.refl
        | @tail y z _ hyz ih =>
          refine ih.tail ?_
          have hr := rookBishopColor_rot ((rbRotEquiv k).symm y) ((rbRotEquiv k).symm z)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hyz] at hr
          generalize rookBishopColor ((rbRotEquiv k).symm y) ((rbRotEquiv k).symm z) = c at hr
          fin_cases c <;> first | rfl | cases hr
      simpa using hPull (hRookConn (rbRotEquiv k u) (rbRotEquiv k v))
    · by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · have hPos : 1 ≤ rbCount u v 3 3 := by
          rw [rbCount_eq_rookBishopP hk u v 3 3]
          generalize hc : rookBishopColor u v = c
          fin_cases c
          · exact False.elim (huv (rookBishopColor_eq_zero_iff.1 hc))
          · simp [rookBishopP]
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            have hs1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
            have hs2 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
            rw [hs1, hs2]; nlinarith
          · simp [rookBishopP]
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            have hs1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
            have hs2 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
            rw [hs1, hs2]; nlinarith
          · change 1 ≤ rookBishopP k 3 3 3
            simp [rookBishopP]
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            have hs1 : m + 2 - 1 = m + 1 := by omega
            rw [hs1]
            have hle : 8 * (m + 2) ≤ 4 * (m + 2) * (m + 1) + 10 := by nlinarith
            omega
        rcases Finset.card_pos.1 hPos with ⟨w, hw⟩
        rw [Finset.mem_filter] at hw
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hw.2.1) hw.2.2


end TruthMines.Results.CliqueGeometrySplitting
