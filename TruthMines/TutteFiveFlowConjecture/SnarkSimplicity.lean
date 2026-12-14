import TruthMines.TutteFiveFlowConjecture.SnarkStrictDefs

/-!
# Absence of Parallel Edges and Internal Gadget Girth Helpers on `flowSnark b`

Proves `flowSnark_no_parallel_edges` for every `b : ℕ` together with internal gadget tagging and
`81`/`64`-pair common-neighbor Boolean lemmas ruling out `3`- and `4`-cycles inside `C` and `X`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma xNoParallel :
    ∀ e₁ e₂ : Fin 10,
      ((xSrc e₁ = xSrc e₂ ∧ xDst e₁ = xDst e₂) ∨
       (xSrc e₁ = xDst e₂ ∧ xDst e₁ = xSrc e₂)) → e₁ = e₂ := by
  decide

private lemma cNoParallel :
    ∀ e₁ e₂ : Fin 11,
      ((cSrc e₁ = cSrc e₂ ∧ cDst e₁ = cDst e₂) ∨
       (cSrc e₁ = cDst e₂ ∧ cDst e₁ = cSrc e₂)) → e₁ = e₂ := by
  decide

private lemma wireSrc_ne_wireDst (b : ℕ) (c₁ c₂ : Fin 3) (j₁ j₂ : Fin (b + 1)) (t₁ t₂ : Fin 2) :
    wireSrc b c₁ j₁ t₁ ≠ wireDst b c₂ j₂ t₂ := by
  dsimp [wireSrc, wireDst]
  split_ifs
  · simp
  · simp only [SnarkV.corner.injEq, not_and]
    intro _
    fin_cases t₁ <;> fin_cases t₂ <;> decide
  · simp only [SnarkV.block.injEq, not_and]
    intro _ _
    fin_cases t₁ <;> fin_cases t₂ <;> decide
  · simp

private lemma wireSrc_injective (b : ℕ) :
    Function.Injective (fun x : Fin 3 × Fin (b + 1) × Fin 2 => wireSrc b x.1 x.2.1 x.2.2) := by
  rintro ⟨c₁, j₁, t₁⟩ ⟨c₂, j₂, t₂⟩ h
  dsimp [wireSrc] at h
  by_cases h1 : (j₁ : ℕ) = 0 <;> by_cases h2 : (j₂ : ℕ) = 0 <;> simp [h1, h2] at h
  · rcases h with ⟨rfl, ht⟩
    have hj : j₁ = j₂ := Fin.ext (h1.trans h2.symm)
    subst hj
    have ht_eq : t₁ = t₂ := by
      fin_cases t₁ <;> fin_cases t₂ <;> simp [cRightTerm] at ht ⊢
    subst ht_eq; rfl
  · rcases h with ⟨rfl, hi, ht⟩
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj
    have ht_eq : t₁ = t₂ := by
      fin_cases t₁ <;> fin_cases t₂ <;> simp [xRightTerm] at ht ⊢
    subst ht_eq; rfl

private lemma wireDst_injective (b : ℕ) :
    Function.Injective (fun x : Fin 3 × Fin (b + 1) × Fin 2 => wireDst b x.1 x.2.1 x.2.2) := by
  rintro ⟨c₁, j₁, t₁⟩ ⟨c₂, j₂, t₂⟩ h
  dsimp [wireDst] at h
  by_cases h1 : (j₁ : ℕ) < b <;> by_cases h2 : (j₂ : ℕ) < b <;> simp [h1, h2] at h
  · rcases h with ⟨rfl, hi, ht⟩
    have hj : j₁ = j₂ := Fin.ext hi
    subst hj
    have ht_eq : t₁ = t₂ := by
      fin_cases t₁ <;> fin_cases t₂ <;> simp [xLeftTerm] at ht ⊢
    subst ht_eq; rfl
  · rcases h with ⟨rfl, ht⟩
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj
    have ht_eq : t₁ = t₂ := by
      fin_cases t₁ <;> fin_cases t₂ <;> simp [cLeftTerm] at ht ⊢
    subst ht_eq; rfl

/-- `flowSnark b` has no parallel edges (together with `flowSnark_loopless`, it is a simple graph). -/
theorem flowSnark_no_parallel_edges (b : ℕ) {e₁ e₂ : SnarkE b}
    (hpar : ((flowSnark b).src e₁ = (flowSnark b).src e₂ ∧
             (flowSnark b).dst e₁ = (flowSnark b).dst e₂) ∨
            ((flowSnark b).src e₁ = (flowSnark b).dst e₂ ∧
             (flowSnark b).dst e₁ = (flowSnark b).src e₂)) :
    e₁ = e₂ := by
  have hc_ne_succ : ∀ c : Fin 3, c ≠ c + 1 := by decide
  have hnot_cInt_wire : ∀ (c₁ : Fin 3) (a₁ : Fin 11) (c₂ : Fin 3) (j₂ : Fin (b + 1)) (t₂ : Fin 2),
      ¬ (((flowSnark b).src (.cInt c₁ a₁) = (flowSnark b).src (.wire c₂ j₂ t₂) ∧
          (flowSnark b).dst (.cInt c₁ a₁) = (flowSnark b).dst (.wire c₂ j₂ t₂)) ∨
         ((flowSnark b).src (.cInt c₁ a₁) = (flowSnark b).dst (.wire c₂ j₂ t₂) ∧
          (flowSnark b).dst (.cInt c₁ a₁) = (flowSnark b).src (.wire c₂ j₂ t₂))) := by
    intro c₁ a₁ c₂ j₂ t₂ hp
    dsimp [flowSnark, wireSrc, wireDst] at hp
    split_ifs at hp
    · rcases hp with ⟨_, hd⟩ | ⟨hs, _⟩
      · simp at hd
      · simp at hs
    · rcases hp with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp only [SnarkV.corner.injEq] at hs hd
      · exact hc_ne_succ c₂ (hs.1.symm.trans hd.1)
      · exact hc_ne_succ c₂ (hd.1.symm.trans hs.1)
    · rcases hp with ⟨hs, _⟩ | ⟨_, hd⟩
      · simp at hs
      · simp at hd
    · rcases hp with ⟨hs, _⟩ | ⟨_, hd⟩
      · simp at hs
      · simp at hd
  have hnot_bInt_wire : ∀ (c₁ : Fin 3) (i₁ : Fin b) (a₁ : Fin 10)
      (c₂ : Fin 3) (j₂ : Fin (b + 1)) (t₂ : Fin 2),
      ¬ (((flowSnark b).src (.bInt c₁ i₁ a₁) = (flowSnark b).src (.wire c₂ j₂ t₂) ∧
          (flowSnark b).dst (.bInt c₁ i₁ a₁) = (flowSnark b).dst (.wire c₂ j₂ t₂)) ∨
         ((flowSnark b).src (.bInt c₁ i₁ a₁) = (flowSnark b).dst (.wire c₂ j₂ t₂) ∧
          (flowSnark b).dst (.bInt c₁ i₁ a₁) = (flowSnark b).src (.wire c₂ j₂ t₂))) := by
    intro c₁ i₁ a₁ c₂ j₂ t₂ hp
    dsimp [flowSnark, wireSrc, wireDst] at hp
    split_ifs at hp
    · rcases hp with ⟨hs, _⟩ | ⟨_, hd⟩
      · simp at hs
      · simp at hd
    · rcases hp with ⟨hs, _⟩ | ⟨_, hd⟩
      · simp at hs
      · simp at hd
    · rcases hp with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp only [SnarkV.block.injEq] at hs hd
      · have h1 := congrArg Fin.val hs.2.1; have h2 := congrArg Fin.val hd.2.1
        dsimp at h1 h2; omega
      · have h1 := congrArg Fin.val hs.2.1; have h2 := congrArg Fin.val hd.2.1
        dsimp at h1 h2; omega
    · rcases hp with ⟨_, hd⟩ | ⟨hs, _⟩
      · simp at hd
      · simp at hs
  cases e₁ <;> cases e₂
  · rcases hpar with ⟨_, hd⟩ | ⟨hs, _⟩
    · simp [flowSnark] at hd; exact congrArg SnarkE.spoke hd
    · simp [flowSnark] at hs
  · rcases hpar with ⟨hs, _⟩ | ⟨hs, _⟩ <;> simp [flowSnark] at hs
  · rcases hpar with ⟨hs, _⟩ | ⟨hs, _⟩ <;> simp [flowSnark] at hs
  · rcases hpar with ⟨hs, _⟩ | ⟨hs, _⟩ <;> dsimp [flowSnark, wireSrc, wireDst] at hs <;>
      split_ifs at hs
  · rcases hpar with ⟨hs, _⟩ | ⟨_, hd⟩
    · simp [flowSnark] at hs
    · simp [flowSnark] at hd
  · rename_i c₁ a₁ c₂ a₂
    rcases hpar with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp only [flowSnark, SnarkV.corner.injEq] at hs hd
    · rcases hs with ⟨rfl, hs'⟩
      exact congrArg (SnarkE.cInt c₁) (cNoParallel a₁ a₂ (Or.inl ⟨hs', hd.2⟩))
    · rcases hs with ⟨rfl, hs'⟩
      exact congrArg (SnarkE.cInt c₁) (cNoParallel a₁ a₂ (Or.inr ⟨hs', hd.2⟩))
  · rcases hpar with ⟨hs, _⟩ | ⟨hs, _⟩ <;> simp [flowSnark] at hs
  · rename_i c₁ a₁ c₂ j₂ t₂
    exact False.elim (hnot_cInt_wire c₁ a₁ c₂ j₂ t₂ hpar)
  · rcases hpar with ⟨hs, _⟩ | ⟨_, hd⟩
    · simp [flowSnark] at hs
    · simp [flowSnark] at hd
  · rcases hpar with ⟨hs, _⟩ | ⟨hs, _⟩ <;> simp [flowSnark] at hs
  · rename_i c₁ i₁ a₁ c₂ i₂ a₂
    rcases hpar with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp only [flowSnark, SnarkV.block.injEq] at hs hd
    · rcases hs with ⟨rfl, rfl, hs'⟩
      exact congrArg (SnarkE.bInt c₁ i₁) (xNoParallel a₁ a₂ (Or.inl ⟨hs', hd.2.2⟩))
    · rcases hs with ⟨rfl, rfl, hs'⟩
      exact congrArg (SnarkE.bInt c₁ i₁) (xNoParallel a₁ a₂ (Or.inr ⟨hs', hd.2.2⟩))
  · rename_i c₁ i₁ a₁ c₂ j₂ t₂
    exact False.elim (hnot_bInt_wire c₁ i₁ a₁ c₂ j₂ t₂ hpar)
  · rcases hpar with ⟨hs, _⟩ | ⟨_, hd⟩
    · dsimp [flowSnark, wireSrc] at hs; split_ifs at hs
    · dsimp [flowSnark, wireDst] at hd; split_ifs at hd
  · rename_i c₁ j₁ t₁ c₂ a₂
    refine False.elim (hnot_cInt_wire c₂ a₂ c₁ j₁ t₁ ?_)
    rcases hpar with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inl ⟨hs.symm, hd.symm⟩
    · exact Or.inr ⟨hd.symm, hs.symm⟩
  · rename_i c₁ j₁ t₁ c₂ i₂ a₂
    refine False.elim (hnot_bInt_wire c₂ i₂ a₂ c₁ j₁ t₁ ?_)
    rcases hpar with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inl ⟨hs.symm, hd.symm⟩
    · exact Or.inr ⟨hd.symm, hs.symm⟩
  · rename_i c₁ j₁ t₁ c₂ j₂ t₂
    rcases hpar with ⟨hs, _⟩ | ⟨hs, _⟩
    · have hinj := @wireSrc_injective b (c₁, j₁, t₁) (c₂, j₂, t₂) hs
      simp only [Prod.mk.injEq] at hinj
      rcases hinj with ⟨rfl, rfl, rfl⟩; rfl
    · exact False.elim (wireSrc_ne_wireDst b c₁ c₂ j₁ j₂ t₁ t₂ hs)

/-! ### Internal Gadget Tagging and Fast `81`/`64`-Pair Girth Check on `C` and `X` -/

def gadgetTag (b : ℕ) : SnarkV b → Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin b)
  | .hub => .inl ()
  | .corner c _ => .inr (.inl c)
  | .block c i _ => .inr (.inr (c, i))

def isInternalLocal (b : ℕ) : SnarkV b → Prop
  | .hub => False
  | .corner _ v => v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 7
  | .block _ _ v => v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 7

lemma same_gadgetTag_of_edge_isInternalLocal (b : ℕ) (e : SnarkE b)
    {u w : SnarkV b}
    (hstep : ((flowSnark b).src e = u ∧ (flowSnark b).dst e = w) ∨
             ((flowSnark b).src e = w ∧ (flowSnark b).dst e = u))
    (hint : isInternalLocal b u) :
    gadgetTag b u = gadgetTag b w := by
  cases e with
  | spoke c =>
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [flowSnark, isInternalLocal] at hint
  | cInt c e₀ =>
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | bInt c i e₀ =>
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | wire c j t =>
    have hnot_src : ¬ isInternalLocal b (wireSrc b c j t) := by
      dsimp [wireSrc]
      split_ifs <;> fin_cases t <;> simp [isInternalLocal, cRightTerm, xRightTerm]
    have hnot_dst : ¬ isInternalLocal b (wireDst b c j t) := by
      dsimp [wireDst]
      split_ifs <;> fin_cases t <;> simp [isInternalLocal, cLeftTerm, xLeftTerm]
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hnot_src hint)
    · exact False.elim (hnot_dst hint)

private lemma cInternal_of_other_endpoint :
    ∀ (e₀ : Fin 11) (v u : Fin 9),
      (v = 0 ∨ v = 3 ∨ v = 5 ∨ v = 6 ∨ v = 8) →
      ((cSrc e₀ = v ∧ cDst e₀ = u) ∨ (cSrc e₀ = u ∧ cDst e₀ = v)) →
      (u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 7) := by
  decide

private lemma xInternal_of_other_endpoint :
    ∀ (e₀ : Fin 10) (v u : Fin 8),
      (v = 0 ∨ v = 3 ∨ v = 5 ∨ v = 6) →
      ((xSrc e₀ = v ∧ xDst e₀ = u) ∨ (xSrc e₀ = u ∧ xDst e₀ = v)) →
      (u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 7) := by
  decide

lemma internal_neighbor_of_corner8 (b : ℕ) (c : Fin 3) (e : SnarkE b) {u : SnarkV b}
    (hne : e ≠ .spoke c)
    (hstep : ((flowSnark b).src e = .corner c 8 ∧ (flowSnark b).dst e = u) ∨
             ((flowSnark b).src e = u ∧ (flowSnark b).dst e = .corner c 8)) :
    isInternalLocal b u ∧ gadgetTag b u = .inr (.inl c) := by
  cases e with
  | spoke c' =>
    rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
    · simp [flowSnark] at hs
    · simp [flowSnark] at hd; exact False.elim (hne (congrArg SnarkE.spoke hd))
  | cInt c' e₀ =>
    rcases hstep with ⟨hs, rfl⟩ | ⟨rfl, hd⟩
    · simp only [flowSnark, SnarkV.corner.injEq] at hs
      rcases hs with ⟨rfl, hs'⟩
      exact ⟨cInternal_of_other_endpoint e₀ 8 (cDst e₀) (by decide) (Or.inl ⟨hs', rfl⟩), rfl⟩
    · simp only [flowSnark, SnarkV.corner.injEq] at hd
      rcases hd with ⟨rfl, hd'⟩
      exact ⟨cInternal_of_other_endpoint e₀ 8 (cSrc e₀) (by decide) (Or.inr ⟨rfl, hd'⟩), rfl⟩
  | bInt c' i' e₀ =>
    rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
    · simp [flowSnark] at hs
    · simp [flowSnark] at hd
  | wire c' j' t' =>
    rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
    · dsimp [flowSnark, wireSrc] at hs
      split_ifs at hs
      fin_cases t' <;> simp [cRightTerm] at hs
    · dsimp [flowSnark, wireDst] at hd
      split_ifs at hd
      fin_cases t' <;> simp [cLeftTerm] at hd

lemma internal_neighbor_of_wireSrc (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2)
    (e : SnarkE b) {u : SnarkV b} (hne : e ≠ .wire c j t)
    (hstep : ((flowSnark b).src e = wireSrc b c j t ∧ (flowSnark b).dst e = u) ∨
             ((flowSnark b).src e = u ∧ (flowSnark b).dst e = wireSrc b c j t)) :
    isInternalLocal b u ∧ gadgetTag b u = gadgetTag b (wireSrc b c j t) := by
  have hw_not_dst : ∀ c' j' t', wireDst b c' j' t' ≠ wireSrc b c j t :=
    fun c' j' t' h => wireSrc_ne_wireDst b c c' j j' t t' h.symm
  cases e with
  | spoke c' =>
    rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
    · dsimp [flowSnark, wireSrc] at hs; split_ifs at hs
    · dsimp [flowSnark, wireSrc] at hd
      split_ifs at hd
      fin_cases t <;> simp [cRightTerm] at hd
  | wire c' j' t' =>
    rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
    · have hinj := @wireSrc_injective b (c', j', t') (c, j, t) hs
      simp only [Prod.mk.injEq] at hinj
      rcases hinj with ⟨rfl, rfl, rfl⟩
      exact False.elim (hne rfl)
    · exact False.elim (hw_not_dst c' j' t' hd)
  | cInt c' e₀ =>
    dsimp [flowSnark, wireSrc] at hstep ⊢
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, ↓reduceDIte] at hstep ⊢
      have hterm : cRightTerm t = 0 ∨ cRightTerm t = 3 ∨ cRightTerm t = 5 ∨
          cRightTerm t = 6 ∨ cRightTerm t = 8 := by fin_cases t <;> decide
      rcases hstep with ⟨hs, rfl⟩ | ⟨rfl, hd⟩
      · simp only [SnarkV.corner.injEq] at hs
        rcases hs with ⟨rfl, hs'⟩
        exact ⟨cInternal_of_other_endpoint e₀ _ _ hterm (Or.inl ⟨hs', rfl⟩), rfl⟩
      · simp only [SnarkV.corner.injEq] at hd
        rcases hd with ⟨rfl, hd'⟩
        exact ⟨cInternal_of_other_endpoint e₀ _ _ hterm (Or.inr ⟨rfl, hd'⟩), rfl⟩
    · rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
      · simp [hj] at hs
      · simp [hj] at hd
  | bInt c' i' e₀ =>
    dsimp [flowSnark, wireSrc] at hstep ⊢
    by_cases hj : (j : ℕ) = 0
    · rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
      · simp [hj] at hs
      · simp [hj] at hd
    · simp only [hj, ↓reduceDIte] at hstep ⊢
      have hterm : xRightTerm t = 0 ∨ xRightTerm t = 3 ∨ xRightTerm t = 5 ∨
          xRightTerm t = 6 := by fin_cases t <;> decide
      rcases hstep with ⟨hs, rfl⟩ | ⟨rfl, hd⟩
      · simp only [SnarkV.block.injEq] at hs
        rcases hs with ⟨rfl, rfl, hs'⟩
        exact ⟨xInternal_of_other_endpoint e₀ _ _ hterm (Or.inl ⟨hs', rfl⟩), rfl⟩
      · simp only [SnarkV.block.injEq] at hd
        rcases hd with ⟨rfl, rfl, hd'⟩
        exact ⟨xInternal_of_other_endpoint e₀ _ _ hterm (Or.inr ⟨rfl, hd'⟩), rfl⟩

lemma internal_neighbor_of_wireDst (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2)
    (e : SnarkE b) {u : SnarkV b} (hne : e ≠ .wire c j t)
    (hstep : ((flowSnark b).src e = wireDst b c j t ∧ (flowSnark b).dst e = u) ∨
             ((flowSnark b).src e = u ∧ (flowSnark b).dst e = wireDst b c j t)) :
    isInternalLocal b u ∧ gadgetTag b u = gadgetTag b (wireDst b c j t) := by
  cases e with
  | spoke c' =>
    rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
    · dsimp [flowSnark, wireDst] at hs; split_ifs at hs
    · dsimp [flowSnark, wireDst] at hd
      split_ifs at hd
      fin_cases t <;> simp [cLeftTerm] at hd
  | wire c' j' t' =>
    rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
    · exact False.elim (wireSrc_ne_wireDst b c' c j' j t' t hs)
    · have hinj := @wireDst_injective b (c', j', t') (c, j, t) hd
      simp only [Prod.mk.injEq] at hinj
      rcases hinj with ⟨rfl, rfl, rfl⟩
      exact False.elim (hne rfl)
  | cInt c' e₀ =>
    dsimp [flowSnark, wireDst] at hstep ⊢
    by_cases hlt : (j : ℕ) < b
    · rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
      · simp [hlt] at hs
      · simp [hlt] at hd
    · simp only [hlt, ↓reduceDIte] at hstep ⊢
      have hterm : cLeftTerm t = 0 ∨ cLeftTerm t = 3 ∨ cLeftTerm t = 5 ∨
          cLeftTerm t = 6 ∨ cLeftTerm t = 8 := by fin_cases t <;> decide
      rcases hstep with ⟨hs, rfl⟩ | ⟨rfl, hd⟩
      · simp only [SnarkV.corner.injEq] at hs
        rcases hs with ⟨rfl, hs'⟩
        exact ⟨cInternal_of_other_endpoint e₀ _ _ hterm (Or.inl ⟨hs', rfl⟩), rfl⟩
      · simp only [SnarkV.corner.injEq] at hd
        rcases hd with ⟨rfl, hd'⟩
        exact ⟨cInternal_of_other_endpoint e₀ _ _ hterm (Or.inr ⟨rfl, hd'⟩), rfl⟩
  | bInt c' i' e₀ =>
    dsimp [flowSnark, wireDst] at hstep ⊢
    by_cases hlt : (j : ℕ) < b
    · simp only [hlt, ↓reduceDIte] at hstep ⊢
      have hterm' : xLeftTerm t = 0 ∨ xLeftTerm t = 3 ∨ xLeftTerm t = 5 ∨
          xLeftTerm t = 6 := by fin_cases t <;> decide
      rcases hstep with ⟨hs, rfl⟩ | ⟨rfl, hd⟩
      · simp only [SnarkV.block.injEq] at hs
        rcases hs with ⟨rfl, rfl, hs'⟩
        exact ⟨xInternal_of_other_endpoint e₀ _ _ hterm' (Or.inl ⟨hs', rfl⟩), rfl⟩
      · simp only [SnarkV.block.injEq] at hd
        rcases hd with ⟨rfl, rfl, hd'⟩
        exact ⟨xInternal_of_other_endpoint e₀ _ _ hterm' (Or.inr ⟨rfl, hd'⟩), rfl⟩
    · rcases hstep with ⟨hs, _⟩ | ⟨_, hd⟩
      · simp [hlt] at hs
      · simp [hlt] at hd

lemma gadgetTag_wireSrc_ne_wireDst (b : ℕ) (c : Fin 3) (j : Fin (b + 1)) (t : Fin 2) :
    gadgetTag b (wireSrc b c j t) ≠ gadgetTag b (wireDst b c j t) := by
  dsimp [wireSrc, wireDst]
  split_ifs with hj h0 hlt
  · simp [gadgetTag]
  · simp [gadgetTag]
  · simp [gadgetTag]; omega
  · simp [gadgetTag]

def xAdjBool (u w : Fin 8) : Bool :=
  (u == 0 && w == 1) || (w == 0 && u == 1) ||
  (u == 1 && w == 2) || (w == 1 && u == 2) ||
  (u == 2 && w == 3) || (w == 2 && u == 3) ||
  (u == 0 && w == 4) || (w == 0 && u == 4) ||
  (u == 1 && w == 5) || (w == 1 && u == 5) ||
  (u == 2 && w == 6) || (w == 2 && u == 6) ||
  (u == 3 && w == 7) || (w == 3 && u == 7) ||
  (u == 5 && w == 7) || (w == 5 && u == 7) ||
  (u == 7 && w == 4) || (w == 7 && u == 4) ||
  (u == 4 && w == 6) || (w == 4 && u == 6)

def cAdjBool (u w : Fin 9) : Bool :=
  (u == 0 && w == 1) || (w == 0 && u == 1) ||
  (u == 1 && w == 8) || (w == 1 && u == 8) ||
  (u == 8 && w == 2) || (w == 8 && u == 2) ||
  (u == 2 && w == 3) || (w == 2 && u == 3) ||
  (u == 0 && w == 4) || (w == 0 && u == 4) ||
  (u == 1 && w == 5) || (w == 1 && u == 5) ||
  (u == 2 && w == 6) || (w == 2 && u == 6) ||
  (u == 3 && w == 7) || (w == 3 && u == 7) ||
  (u == 5 && w == 7) || (w == 5 && u == 7) ||
  (u == 7 && w == 4) || (w == 7 && u == 4) ||
  (u == 4 && w == 6) || (w == 4 && u == 6)

lemma xAdjBool_of_edge :
    ∀ (e : Fin 10) (u w : Fin 8),
      ((xSrc e = u ∧ xDst e = w) ∨ (xSrc e = w ∧ xDst e = u)) →
      xAdjBool u w = true := by
  decide

lemma cAdjBool_of_edge :
    ∀ (e : Fin 11) (u w : Fin 9),
      ((cSrc e = u ∧ cDst e = w) ∨ (cSrc e = w ∧ cDst e = u)) →
      cAdjBool u w = true := by
  decide

private def xCommonNbrs (u w : Fin 8) : ℕ :=
  b2n (xAdjBool u 0 && xAdjBool w 0) + b2n (xAdjBool u 1 && xAdjBool w 1) +
  b2n (xAdjBool u 2 && xAdjBool w 2) + b2n (xAdjBool u 3 && xAdjBool w 3) +
  b2n (xAdjBool u 4 && xAdjBool w 4) + b2n (xAdjBool u 5 && xAdjBool w 5) +
  b2n (xAdjBool u 6 && xAdjBool w 6) + b2n (xAdjBool u 7 && xAdjBool w 7)

private def cCommonNbrs (u w : Fin 9) : ℕ :=
  b2n (cAdjBool u 0 && cAdjBool w 0) + b2n (cAdjBool u 1 && cAdjBool w 1) +
  b2n (cAdjBool u 2 && cAdjBool w 2) + b2n (cAdjBool u 3 && cAdjBool w 3) +
  b2n (cAdjBool u 4 && cAdjBool w 4) + b2n (cAdjBool u 5 && cAdjBool w 5) +
  b2n (cAdjBool u 6 && cAdjBool w 6) + b2n (cAdjBool u 7 && cAdjBool w 7) +
  b2n (cAdjBool u 8 && cAdjBool w 8)

lemma xNoTriangle_bool :
    ∀ u w z : Fin 8, xAdjBool u w = true → xAdjBool w z = true → xAdjBool z u = false := by
  decide

lemma cNoTriangle_bool :
    ∀ u w z : Fin 9, cAdjBool u w = true → cAdjBool w z = true → cAdjBool z u = false := by
  decide

lemma xNoFourCycle_bool :
    ∀ u w : Fin 8, u ≠ w → xCommonNbrs u w ≤ 1 := by
  decide

lemma cNoFourCycle_bool :
    ∀ u w : Fin 9, u ≠ w → cCommonNbrs u w ≤ 1 := by
  decide

lemma two_le_xCommonNbrs_of_two {u w y₁ y₂ : Fin 8} (hne : y₁ ≠ y₂)
    (h1u : xAdjBool u y₁ = true) (h1w : xAdjBool w y₁ = true)
    (h2u : xAdjBool u y₂ = true) (h2w : xAdjBool w y₂ = true) :
    2 ≤ xCommonNbrs u w := by
  have hsum : xCommonNbrs u w = ∑ y : Fin 8, b2n (xAdjBool u y && xAdjBool w y) := by
    dsimp [xCommonNbrs]; rw [Fin.sum_univ_eight]
  rw [hsum]
  have hu := Finset.sdiff_union_of_subset (Finset.subset_univ ({y₁, y₂} : Finset (Fin 8)))
  rw [← hu, Finset.sum_union Finset.sdiff_disjoint, Finset.sum_pair hne]
  have hb1 : b2n (xAdjBool u y₁ && xAdjBool w y₁) = 1 := by simp [h1u, h1w, b2n]
  have hb2 : b2n (xAdjBool u y₂ && xAdjBool w y₂) = 1 := by simp [h2u, h2w, b2n]
  omega

lemma two_le_cCommonNbrs_of_two {u w y₁ y₂ : Fin 9} (hne : y₁ ≠ y₂)
    (h1u : cAdjBool u y₁ = true) (h1w : cAdjBool w y₁ = true)
    (h2u : cAdjBool u y₂ = true) (h2w : cAdjBool w y₂ = true) :
    2 ≤ cCommonNbrs u w := by
  have hsum : cCommonNbrs u w = ∑ y : Fin 9, b2n (cAdjBool u y && cAdjBool w y) := by
    dsimp [cCommonNbrs]; rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  rw [hsum]
  have hu := Finset.sdiff_union_of_subset (Finset.subset_univ ({y₁, y₂} : Finset (Fin 9)))
  rw [← hu, Finset.sum_union Finset.sdiff_disjoint, Finset.sum_pair hne]
  have hb1 : b2n (cAdjBool u y₁ && cAdjBool w y₁) = 1 := by simp [h1u, h1w, b2n]
  have hb2 : b2n (cAdjBool u y₂ && cAdjBool w y₂) = 1 := by simp [h2u, h2w, b2n]
  omega


end TruthMines.TutteFiveFlowConjecture
