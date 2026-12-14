import TruthMines.TutteFiveFlowConjecture.SnarkStrictDefs

/-!
# Cut-Bit Accounting and Two Disjoint Cyclic Ring Tracks on `flowSnark b`

Defines edge cut-bit indicators and two edge-disjoint `3 * (b + 1)`-segment cyclic vertex/edge
tracks around `flowSnark b`, establishing `one_le_segEdge_cutBit_of_ne`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

def cutBit (b : ℕ) (S : Finset (SnarkV b)) (e : SnarkE b) : ℕ :=
  b2n (decide ((flowSnark b).src e ∈ S) != decide ((flowSnark b).dst e ∈ S))

lemma cutBit_wire (b : ℕ) (S : Finset (SnarkV b))
    (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2) :
    cutBit b S (.wire c j t) =
      b2n (decide (wireSrc b c j t ∈ S) != decide (wireDst b c j t ∈ S)) :=
  rfl

private lemma card_cutEdges_eq_sum_cutBit (b : ℕ) (S : Finset (SnarkV b)) :
    (cutEdges (flowSnark b) S).card = ∑ e : SnarkE b, cutBit b S e := by
  have hmem : ∀ e : SnarkE b,
      e ∈ cutEdges (flowSnark b) S ↔
        (decide ((flowSnark b).src e ∈ S) != decide ((flowSnark b).dst e ∈ S)) = true := by
    intro e
    rw [mem_cutEdges_iff, CrossesCut]
    by_cases hs : (flowSnark b).src e ∈ S <;> by_cases hd : (flowSnark b).dst e ∈ S <;>
      simp [hs, hd]
  have heq :
      cutEdges (flowSnark b) S =
      Finset.univ.filter (fun e : SnarkE b =>
        (decide ((flowSnark b).src e ∈ S) != decide ((flowSnark b).dst e ∈ S)) = true) := by
    ext e; simp [hmem e]
  rw [heq, Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma sum_cutBit_le_card_cutEdges_of_injective
    {α : Type} [Fintype α] (b : ℕ) (S : Finset (SnarkV b))
    (emb : α → SnarkE b) (hemb : Function.Injective emb) :
    ∑ a : α, cutBit b S (emb a) ≤ (cutEdges (flowSnark b) S).card := by
  classical
  rw [card_cutEdges_eq_sum_cutBit]
  let A : Finset (SnarkE b) := Finset.univ.image emb
  have himg : ∑ a : α, cutBit b S (emb a) = ∑ e ∈ A, cutBit b S e :=
    (Finset.sum_image (fun _ _ _ _ h => hemb h)).symm
  rw [himg]
  have hu : (Finset.univ \ A) ∪ A = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ A)
  rw [← hu, Finset.sum_union Finset.sdiff_disjoint]
  omega

lemma card_SnarkV_eq_sum (b : ℕ) (S : Finset (SnarkV b)) :
    S.card =
      b2n (decide (SnarkV.hub ∈ S)) +
      (∑ c : Fin 3, cMaskCard (fun v => decide (SnarkV.corner c v ∈ S))) +
      (∑ c : Fin 3, ∑ i : Fin b, xMaskCard (fun v => decide (SnarkV.block c i v ∈ S))) := by
  have hS : S.card = ∑ w : SnarkV b, b2n (decide (w ∈ S)) := by
    have heq : S = Finset.univ.filter (fun w : SnarkV b => decide (w ∈ S) = true) := by
      ext w; simp
    conv_lhs => rw [heq]
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hS, ← Equiv.sum_comp (snarkVEquiv b)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  dsimp [snarkVEquiv, cMaskCard, xMaskCard]
  ac_rfl

def ringEquiv (b : ℕ) :
    have : NeZero (3 * (b + 1)) := ⟨by omega⟩
    ZMod (3 * (b + 1)) ≃ Fin 3 × Fin (b + 1) := by
  haveI : NeZero (3 * (b + 1)) := ⟨by omega⟩
  exact
    { toFun := fun r =>
        (⟨r.val / (b + 1),
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := ZMod.val_lt r; omega)⟩,
         ⟨r.val % (b + 1), Nat.mod_lt _ (by omega)⟩)
      invFun := fun ⟨c, j⟩ => ((c.1 * (b + 1) + j.1 : ℕ) : ZMod (3 * (b + 1)))
      left_inv := fun r => by
        dsimp
        have hdiv : (r.val / (b + 1)) * (b + 1) + r.val % (b + 1) = r.val :=
          Nat.div_add_mod' r.val (b + 1)
        rw [hdiv, ZMod.natCast_zmod_val]
      right_inv := fun ⟨c, j⟩ => by
        have hc := c.2
        have hj := j.2
        have hlt : c.1 * (b + 1) + j.1 < 3 * (b + 1) := by nlinarith
        have hval : (((c.1 * (b + 1) + j.1 : ℕ) : ZMod (3 * (b + 1)))).val =
            c.1 * (b + 1) + j.1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        ext <;> dsimp <;> rw [hval]
        · rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
        · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj] }

def ringVert (b : ℕ) (t : Fin 2) (g : Fin 3 × Fin (b + 1)) : SnarkV b :=
  if h : (g.2 : ℕ) = 0 then
    .corner g.1 (cLeftTerm t)
  else
    .block g.1 ⟨(g.2 : ℕ) - 1, by omega⟩ (xLeftTerm t)

def segEdge (b : ℕ) (t : Fin 2) (g : Fin 3 × Fin (b + 1)) : Fin 3 → SnarkE b
  | 0 =>
    if h : (g.2 : ℕ) = 0 then
      .cInt g.1 (if t = 0 then 0 else 3)
    else
      .bInt g.1 ⟨(g.2 : ℕ) - 1, by omega⟩ (if t = 0 then 0 else 2)
  | 1 =>
    if h : (g.2 : ℕ) = 0 then
      .cInt g.1 (if t = 0 then 5 else 6)
    else
      .bInt g.1 ⟨(g.2 : ℕ) - 1, by omega⟩ (if t = 0 then 4 else 5)
  | 2 => .wire g.1 g.2 t

lemma segEdge_injective (b : ℕ) :
    Function.Injective (fun x : Fin 2 × (Fin 3 × Fin (b + 1)) × Fin 3 =>
      segEdge b x.1 x.2.1 x.2.2) := by
  rintro ⟨t₁, ⟨c₁, j₁⟩, s₁⟩ ⟨t₂, ⟨c₂, j₂⟩, s₂⟩ heq
  dsimp [segEdge] at heq
  fin_cases s₁ <;> fin_cases s₂
  · by_cases h1 : (j₁ : ℕ) = 0 <;> by_cases h2 : (j₂ : ℕ) = 0 <;> simp [h1, h2] at heq
    · rcases heq with ⟨rfl, ht⟩
      have hj : j₁ = j₂ := Fin.ext (h1.trans h2.symm)
      subst hj
      fin_cases t₁ <;> fin_cases t₂ <;> simp at ht ⊢
    · rcases heq with ⟨rfl, hi, ht⟩
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hj
      fin_cases t₁ <;> fin_cases t₂ <;> simp at ht ⊢
  · by_cases h1 : (j₁ : ℕ) = 0 <;> by_cases h2 : (j₂ : ℕ) = 0 <;> simp [h1, h2] at heq
    · fin_cases t₁ <;> fin_cases t₂ <;> simp at heq
    · fin_cases t₁ <;> fin_cases t₂ <;> simp at heq
  · by_cases h1 : (j₁ : ℕ) = 0 <;> simp [h1] at heq
  · by_cases h1 : (j₁ : ℕ) = 0 <;> by_cases h2 : (j₂ : ℕ) = 0 <;> simp [h1, h2] at heq
    · fin_cases t₁ <;> fin_cases t₂ <;> simp at heq
    · fin_cases t₁ <;> fin_cases t₂ <;> simp at heq
  · by_cases h1 : (j₁ : ℕ) = 0 <;> by_cases h2 : (j₂ : ℕ) = 0 <;> simp [h1, h2] at heq
    · rcases heq with ⟨rfl, ht⟩
      have hj : j₁ = j₂ := Fin.ext (h1.trans h2.symm)
      subst hj
      fin_cases t₁ <;> fin_cases t₂ <;> simp at ht ⊢
    · rcases heq with ⟨rfl, hi, ht⟩
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hj
      fin_cases t₁ <;> fin_cases t₂ <;> simp at ht ⊢
  · by_cases h1 : (j₁ : ℕ) = 0 <;> simp [h1] at heq
  · by_cases h2 : (j₂ : ℕ) = 0 <;> simp [h2] at heq
  · by_cases h2 : (j₂ : ℕ) = 0 <;> simp [h2] at heq
  · rcases heq with ⟨rfl, rfl, rfl⟩; rfl

lemma ringEquiv_succ_ringVert (b : ℕ) (t : Fin 2) [NeZero (3 * (b + 1))]
    (r : ZMod (3 * (b + 1))) :
    ringVert b t (ringEquiv b (r + 1)) =
    wireDst b (ringEquiv b r).1 (ringEquiv b r).2 t := by
  set g := ringEquiv b r with hg_def
  rcases g with ⟨c, j⟩
  have hr_eq : r = (ringEquiv b).symm (c, j) := by
    rw [hg_def, Equiv.symm_apply_apply]
  have hr1 : r + 1 = ((c.1 * (b + 1) + j.1 + 1 : ℕ) : ZMod (3 * (b + 1))) := by
    rw [hr_eq]
    dsimp [ringEquiv]
    push_cast
    ring
  by_cases hlt : (j : ℕ) < b
  · have hnext : r + 1 = (ringEquiv b).symm (c, ⟨j.1 + 1, by omega⟩) := by
      rw [hr1]; dsimp [ringEquiv]; push_cast; ring
    rw [hnext, Equiv.apply_symm_apply]
    dsimp [ringVert, wireDst]
    simp [hlt]
  · have hj_eq : j.1 = b := by omega
    have hnext : r + 1 = (ringEquiv b).symm (c + 1, 0) := by
      rw [hr1, hj_eq]
      dsimp [ringEquiv]
      fin_cases c
      · congr 1; dsimp; omega
      · congr 1; dsimp; omega
      · have h3 : 2 * (b + 1) + b + 1 = 3 * (b + 1) := by ring
        change ((2 * (b + 1) + b + 1 : ℕ) : ZMod (3 * (b + 1))) =
          (((((2 : Fin 3) + 1).val) * (b + 1) + 0 : ℕ) : ZMod (3 * (b + 1)))
        have h0 : (((2 : Fin 3) + 1).val) = 0 := by decide
        rw [h3, h0]
        simp
    rw [hnext, Equiv.apply_symm_apply]
    dsimp [ringVert, wireDst]
    simp [hlt]

lemma one_le_segEdge_cutBit_of_ne (b : ℕ) (S : Finset (SnarkV b)) (t : Fin 2)
    (g : Fin 3 × Fin (b + 1))
    (hne : decide (ringVert b t g ∈ S) ≠ decide (wireDst b g.1 g.2 t ∈ S)) :
    1 ≤ ∑ s : Fin 3, cutBit b S (segEdge b t g s) := by
  have h3Step : ∀ a m1 m2 d : Bool, a ≠ d →
      1 ≤ b2n (a != m1) + b2n (m1 != m2) + b2n (m2 != d) := by decide
  have h3Step_rev : ∀ a m1 m2 d : Bool, a ≠ d →
      1 ≤ b2n (m1 != a) + b2n (m1 != m2) + b2n (m2 != d) := by decide
  rw [Fin.sum_univ_three]
  rcases g with ⟨c, j⟩
  by_cases hj : (j : ℕ) = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    fin_cases t
    · simp only [ringVert, Fin.val_zero, ↓reduceDIte, cLeftTerm] at hne
      exact h3Step _ _ _ _ hne
    · simp only [ringVert, Fin.val_zero, ↓reduceDIte, cLeftTerm] at hne
      exact h3Step_rev _ _ _ _ hne
  · fin_cases t
    · simp only [ringVert, hj, ↓reduceDIte, xLeftTerm] at hne
      simp only [segEdge, cutBit, flowSnark, wireSrc, hj, ↓reduceDIte, xRightTerm, xSrc, xDst]
      exact h3Step _ _ _ _ hne
    · simp only [ringVert, hj, ↓reduceDIte, xLeftTerm] at hne
      simp only [segEdge, cutBit, flowSnark, wireSrc, hj, ↓reduceDIte, xRightTerm, xSrc, xDst]
      exact h3Step_rev _ _ _ _ hne


end TruthMines.TutteFiveFlowConjecture
