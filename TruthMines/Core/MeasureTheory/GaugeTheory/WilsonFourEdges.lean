module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonCorner

/-!
# The four links of one deleted plaquette

A period of at least three rules out a reversed pair of parallel edges
at distinct bases. Each remaining face touches at most one of the four
variables, with at most five such faces at each variable.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin

open WilsonGradient WilsonCorner WilsonPolymer

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def touches (p : Plaquette4D L) (e : Link4D L) := ∃ i, plaquetteEdge p i = e

def otherFaces (p : Plaquette4D L) (e : Link4D L) :=
  (sourceFaces {e}).erase p

theorem mem_otherFaces {p q : Plaquette4D L} {e : Link4D L} :
    q ∈ otherFaces p e ↔ q ≠ p ∧ touches q e := by
  simp [otherFaces,mem_sourceFaces,touches]

theorem card_otherFaces {p : Plaquette4D L} {e : Link4D L} (he : touches p e) :
    (otherFaces p e).card ≤ 5 := by
  have hp : p ∈ sourceFaces {e} := by simpa [mem_sourceFaces,touches] using he
  have ha := card_sourceFaces_le (L := L) {e}
  rw [Finset.card_singleton] at ha
  rw [otherFaces,Finset.card_erase_of_mem hp]
  omega

theorem edges_inj (hL : ∀ d, 2 ≤ L d) (p : Plaquette4D L) :
    Function.Injective (plaquetteEdge p) := by
  intro i j he
  have h := p.2
  have hu := shift_ne hL p.1.1 p.1.2.1
  have hv := shift_ne hL p.1.1 p.1.2.2
  fin_cases i <;> fin_cases j <;>
    simp [plaquetteEdge,hu,hv,Ne.symm hu,Ne.symm hv,h.ne,h.ne.symm] at he ⊢

private def Along (x : Site4D L) (d : Fin 4) (y : Site4D L) :=
  y = x ∨ y = shiftSite x d

private def Axes (p : Plaquette4D L) (d e : Fin 4) :=
  (d = p.1.2.1 ∧ e = p.1.2.2) ∨ (d = p.1.2.2 ∧ e = p.1.2.1)

omit [∀ i, NeZero (L i)] in
private theorem direction {p : Plaquette4D L} {e : Link4D L} (h : touches p e) :
    ∃ d, Axes p e.2 d ∧ Along p.1.1 d e.1 := by
  obtain ⟨i,rfl⟩ := h
  fin_cases i
  · exact ⟨_,Or.inl ⟨rfl,rfl⟩, Or.inl rfl⟩
  · exact ⟨_,Or.inr ⟨rfl,rfl⟩, Or.inr rfl⟩
  · exact ⟨_,Or.inl ⟨rfl,rfl⟩, Or.inr rfl⟩
  · exact ⟨_,Or.inr ⟨rfl,rfl⟩, Or.inl rfl⟩

omit [∀ i, NeZero (L i)] in
private theorem away {x y z : Site4D L} {d e : Fin 4}
    (hx : Along x d z) (hy : Along y d z) (hne : e ≠ d) : x e = y e := by
  have aux (v : Site4D L) (h : Along v d z) : z e = v e := by
    rcases h with rfl|rfl
    · rfl
    · simp [shiftSite,Function.update_of_ne hne]
  exact (aux x hx).symm.trans (aux y hy)

omit [∀ i, NeZero (L i)] in
private theorem no_return (hL : ∀ d, 3 ≤ L d) (x : Site4D L) (d e : Fin 4) :
    shiftSite (shiftSite x d) e ≠ x := by
  intro h
  have hw := congrFun h d
  by_cases he : d=e
  · subst e
    have htwo : (2 : ZMod (L d)) ≠ 0 := by
      intro ht
      have hu : ((2 : ℕ) : ZMod (L d)) = 0 := by simpa using ht
      have hv := congrArg ZMod.val hu
      rw [ZMod.val_cast_of_lt (hL d)] at hv
      simp at hv
    simp only [shiftSite,Function.update_self,add_assoc] at hw
    apply htwo
    have hu : x d + (2 : ZMod (L d)) = x d + 0 := by simpa [one_add_one_eq_two] using hw
    exact add_left_cancel hu
  · let : Fact (1 < L d) := ⟨by have := hL d; omega⟩
    simp [shiftSite,Function.update_of_ne he] at hw

private theorem parallel_pair (hL : ∀ d, 3 ≤ L d) {x y z w : Site4D L}
    {d e : Fin 4} (hz : z ≠ w) (hx : Along x d z) (hx' : Along x d w)
    (hy : Along y e z) (hy' : Along y e w) : x = y ∧ d = e := by
  have unique (g : shiftSite x d = shiftSite x e) : d=e := by
    have h₂ (j) : 2 ≤ L j := by have := hL j; omega
    rcases lt_trichotomy d e with h|h|h
    · exact (shifts_ne h₂ _ h g).elim
    · exact h
    · exact (shifts_ne h₂ _ h g.symm).elim
  rcases hx with h|h <;> rcases hx' with f|f <;> rcases hy with g|g <;> rcases hy' with j|j
  all_goals try first | exact (hz (h.trans f.symm)).elim | exact (hz (g.trans j.symm)).elim
  · have eq := h.symm.trans g
    exact ⟨eq,unique (by rw [← f, j, eq])⟩
  · exact (no_return hL x d e (by rw [← f, j, ← g, h])).elim
  · exact (no_return hL x d e (by rw [← h, g, ← j, f])).elim
  · have eq := f.symm.trans j
    exact ⟨eq,unique (by rw [← h, g, eq])⟩

theorem shared (hL : ∀ d, 3 ≤ L d) {p q : Plaquette4D L} {e f : Link4D L}
    (h : q ≠ p) (h₁ : touches p e) (h₂ : touches q e)
    (h₃ : touches p f) (h₄ : touches q f) : e = f := by
  by_contra hn
  obtain ⟨d,hd,hz⟩ := direction h₁
  obtain ⟨j,hj,hw⟩ := direction h₂
  obtain ⟨s,hs,hz'⟩ := direction h₃
  obtain ⟨t,ht,hw'⟩ := direction h₄
  have hp := p.2
  have hq := q.2
  apply h
  apply Subtype.ext
  rw [Prod.ext_iff,Prod.ext_iff]
  unfold Axes at hd hj hs ht
  by_cases he : e.2 = f.2
  · have huv : e.1 ≠ f.1 := fun hu => hn (Prod.ext hu he)
    have hds : d=s := by omega
    have hjt : j=t := by omega
    subst s t
    obtain ⟨hv,hk⟩ := parallel_pair hL huv hz hz' hw hw'
    exact ⟨hv.symm,by omega,by omega⟩
  · have h₀ : d=j := by omega
    have h₅ : s=t := by omega
    have h₆ : d≠s := by omega
    subst j t
    refine ⟨?_,by omega,by omega⟩
    funext i
    by_cases hi : i = d
    · subst i; exact away hw' hz' h₆
    · exact away hw hz hi

end TruthMines.Core.MeasureTheory.GaugeTheory.DeletedSpin
