module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # A three-color walk without alternation has at most five cross edges -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

private def alternatesAt (c : Fin 6 → Fin 3) (a b d e : Fin 6) : Prop :=
  c a=c d ∧ c b=c e ∧ c a≠c b

private instance (c : Fin 6 → Fin 3) (a b d e : Fin 6) : Decidable (alternatesAt c a b d e) :=
  inferInstanceAs (Decidable (c a=c d ∧ c b=c e ∧ c a≠c b))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The finite check has only six three-valued letters; it is reduced
by the kernel, independent of all geometric data. -/
private theorem six_color_check :
    ∀ a b c d e f : Fin 3, a≠b → b≠c → c≠d → d≠e → e≠f →
      let g : Fin 6 → Fin 3 := ![a,b,c,d,e,f]
      alternatesAt g 0 1 2 3 ∨
      alternatesAt g 0 1 2 4 ∨
      alternatesAt g 0 1 2 5 ∨
      alternatesAt g 0 1 3 4 ∨
      alternatesAt g 0 1 3 5 ∨
      alternatesAt g 0 1 4 5 ∨
      alternatesAt g 0 2 3 4 ∨
      alternatesAt g 0 2 3 5 ∨
      alternatesAt g 0 2 4 5 ∨
      alternatesAt g 0 3 4 5 ∨
      alternatesAt g 1 2 3 4 ∨
      alternatesAt g 1 2 3 5 ∨
      alternatesAt g 1 2 4 5 ∨
      alternatesAt g 1 3 4 5 ∨
      alternatesAt g 2 3 4 5 := by
  intro a b c d e f h₁ h₂ h₃ h₄ h₅
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals fin_cases c <;> try contradiction
  all_goals fin_cases d <;> try contradiction
  all_goals fin_cases e <;> try contradiction
  all_goals fin_cases f <;> try contradiction
  all_goals decide

theorem six_colors_force_alternation (c : Fin 6 → Fin 3)
    (h : ∀ i : Fin 5,c i.castSucc≠c i.succ) :
    ∃ a b d e : Fin 6, a < b ∧ b < d ∧ d < e ∧ c a=c d ∧ c b=c e ∧ c a≠c b := by
  have htab : (![c 0,c 1,c 2,c 3,c 4,c 5] : Fin 6 → Fin 3)=c := by
    ext i
    fin_cases i <;> rfl
  have H := six_color_check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (h 0) (h 1) (h 2) (h 3) (h 4)
  dsimp only at H
  rw [htab] at H
  rcases H with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14
  · exact ⟨0,1,2,3,by decide,by decide,by decide,h0.1,h0.2.1,h0.2.2⟩
  · exact ⟨0,1,2,4,by decide,by decide,by decide,h1.1,h1.2.1,h1.2.2⟩
  · exact ⟨0,1,2,5,by decide,by decide,by decide,h2.1,h2.2.1,h2.2.2⟩
  · exact ⟨0,1,3,4,by decide,by decide,by decide,h3.1,h3.2.1,h3.2.2⟩
  · exact ⟨0,1,3,5,by decide,by decide,by decide,h4.1,h4.2.1,h4.2.2⟩
  · exact ⟨0,1,4,5,by decide,by decide,by decide,h5.1,h5.2.1,h5.2.2⟩
  · exact ⟨0,2,3,4,by decide,by decide,by decide,h6.1,h6.2.1,h6.2.2⟩
  · exact ⟨0,2,3,5,by decide,by decide,by decide,h7.1,h7.2.1,h7.2.2⟩
  · exact ⟨0,2,4,5,by decide,by decide,by decide,h8.1,h8.2.1,h8.2.2⟩
  · exact ⟨0,3,4,5,by decide,by decide,by decide,h9.1,h9.2.1,h9.2.2⟩
  · exact ⟨1,2,3,4,by decide,by decide,by decide,h10.1,h10.2.1,h10.2.2⟩
  · exact ⟨1,2,3,5,by decide,by decide,by decide,h11.1,h11.2.1,h11.2.2⟩
  · exact ⟨1,2,4,5,by decide,by decide,by decide,h12.1,h12.2.1,h12.2.2⟩
  · exact ⟨1,3,4,5,by decide,by decide,by decide,h13.1,h13.2.1,h13.2.2⟩
  · exact ⟨2,3,4,5,by decide,by decide,by decide,h14.1,h14.2.1,h14.2.2⟩

/-- Read the colors just before a cross edge. Adjacent entries of
that compressed list differ, so six entries would force ABAB. -/
theorem cross_edges_card_le_five_of_no_alternation (col : ℕ → Fin 3) (N : ℕ)
    (hNo : ∀ a b c d,a < b → b < c → c < d → d < N →
      col a=col c → col b=col d → col a≠col b → False) :
    ((Finset.range N).filter (fun i => col i≠col (i+1))).card≤5 := by
  classical
  let Q := (Finset.range N).filter (fun i => col i≠col (i+1))
  change Q.card≤5
  by_contra! h
  have hQ : 6≤Q.card := by omega
  let e := Q.orderIsoOfFin rfl
  let g (i : Fin 6) : ℕ := (e (Fin.castLE hQ i)).val
  have hG (i : Fin 6) : g i∈Q := (e (Fin.castLE hQ i)).property
  have hMono : StrictMono g := by
    intro i j hij
    exact e.strictMono (show Fin.castLE hQ i < Fin.castLE hQ j from hij)
  have hGap (i : Fin 5) (j : ℕ) (hj : g i.castSucc < j) (hj' : j < g i.succ) : col j=col (j+1) := by
    by_contra hne
    have hb : j<N := hj'.trans (Finset.mem_range.mp (Finset.mem_filter.mp (hG i.succ)).1)
    have hMem : j∈Q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb,hne⟩
    let k := e.symm ⟨j,hMem⟩
    have h₁ : Fin.castLE hQ i.castSucc < k := by
      have H : e (Fin.castLE hQ i.castSucc) < (⟨j,hMem⟩ : Q) := hj
      simpa only [k,e.symm_apply_apply] using e.symm.strictMono H
    have h₂ : k < Fin.castLE hQ i.succ := by
      have H : (⟨j,hMem⟩ : Q) < e (Fin.castLE hQ i.succ) := hj'
      simpa only [k,e.symm_apply_apply] using e.symm.strictMono H
    change i.val < k.val at h₁
    change k.val < i.val+1 at h₂
    omega
  have hDiff (i : Fin 5) : col (g i.castSucc)≠col (g i.succ) := by
    have h₁ := (Finset.mem_filter.mp (hG i.castSucc)).2
    suffices he : col (g i.castSucc+1)=col (g i.succ) by simpa only [← he] using h₁
    have H (j : ℕ) (hj : g i.castSucc+1 ≤ j) (hj' : j≤g i.succ) :
        col (g i.castSucc+1)=col j := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hEq : g i.castSucc+1=j+1
        · rw [hEq]
        · exact (ih (by omega) (by omega)).trans (hGap i j (by omega) (by omega))
    exact H _ (by have hm := hMono (show i.castSucc<i.succ from Nat.lt_succ_self i); omega) le_rfl
  obtain ⟨a,b,c,d,hab,hbc,hcd,ha,hb,hn⟩ := six_colors_force_alternation (col ∘ g) hDiff
  exact hNo _ _ _ _ (hMono hab) (hMono hbc) (hMono hcd)
    (Finset.mem_range.mp (Finset.mem_filter.mp (hG d)).1) ha hb hn

end TruthMines.FewDistances.ThreeDistance64
