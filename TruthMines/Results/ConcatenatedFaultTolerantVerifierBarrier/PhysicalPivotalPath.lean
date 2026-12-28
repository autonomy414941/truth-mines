module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.SubtreeSignCorrectness

/-! A pivotal path of the actual X error mask forces a bad rectangle or a
bad sibling at each ancestor. The good-subtree calculation permits every
inherited Pauli, so these ancestor events use disjoint spacetime footprints. -/
@[expose] public section
set_option autoImplicit false
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

private theorem offPathSibling_pair (b c d : Fin 3)
    (hc : c≠b) (hd : d≠b) (hcd : c≠d) :
    (c=b+1 ∧ d=b+2) ∨ (c=b+2 ∧ d=b+1) := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private theorem subtreeSign_child_clean_of_good {D L j r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (h : j+(r+1)=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^j)) (P : Fin D × Fin (2^D) → ABNBellLabel) (a c : Fin 3)
    (hClean : ¬∃ loc ∈ frameGlobalRegion hqD b br ⟨j,by omega⟩ p, P loc ≠ .bI)
    (hc : ¬(frameTree hqD b br r (j+1) (by omega) (childPrefix p (pathChild a c))).bad
      (fun loc => P loc ≠ .bI)) :
    concatShorSign r (concatSubBlock (subtreeErrorMask hqD h hMem b br p P) a c) =
      if (pathChild a c).1<3 then (subtreeEntryLabel hqD h hMem b br p P).xBit else 0 := by
  rw [subtreeErrorMask_child hqD h hMem b br p P a c,
    subtreeSign_of_good hqD hMem b br P _ _ _ _ hc,
    subtreeEntryLabel_child hqD h hMem b br p P (pathChild a c),
    frameLabelsAt_six_clean_xBit hqD (show j+1+r=L by omega) hMem b br p P hClean,
    ←subtreeEntryLabel_frame hqD h hMem b br p P]

theorem physical_pivotalPath_event {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (P : Fin D × Fin (2^D) → ABNBellLabel) :
    ∀ {r : ℕ} (t : ShorLeaf r) j (h : j+r=L) (p : Fin (9^j)),
      t.pivotalPath (subtreeErrorMask hqD h hMem b br p P) →
      ∀ i : Fin r, (frameTree hqD b br r j h p).pivotEvent t (fun loc => P loc ≠ .bI) i := by
  intro r t
  induction t with
  | zero =>
    intro j h p _ i
    exact Fin.elim0 i
  | @succ r a c t ih =>
    intro j h p hp i
    rcases hp with ⟨⟨d,e,hd,he,hde,hne⟩,hpath⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · change (∃ loc ∈ frameGlobalRegion hqD b br ⟨j,by omega⟩ p, P loc≠.bI) ∨
        (frameTree hqD b br r (j+1) (by omega) (childPrefix p (pathSibling₁ a c))).bad
          (fun loc => P loc ≠ .bI) ∨
        (frameTree hqD b br r (j+1) (by omega) (childPrefix p (pathSibling₂ a c))).bad
          (fun loc => P loc ≠ .bI)
      by_contra hn
      push Not at hn
      have hgd : ¬(frameTree hqD b br r (j+1) (by omega) (childPrefix p (pathChild a d))).bad
          (fun loc => P loc ≠ .bI) := by
        rcases offPathSibling_pair c d e hd he hde with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact hn.2.1
        · exact hn.2.2
      have hge : ¬(frameTree hqD b br r (j+1) (by omega) (childPrefix p (pathChild a e))).bad
          (fun loc => P loc ≠ .bI) := by
        rcases offPathSibling_pair c d e hd he hde with ⟨_,rfl⟩|⟨_,rfl⟩
        · exact hn.2.2
        · exact hn.2.1
      have hClean : ¬∃ loc ∈ frameGlobalRegion hqD b br ⟨j,by omega⟩ p, P loc≠.bI := by
        rintro ⟨loc,hl,hn'⟩
        exact hn' (hn.1 loc hl)
      apply hne
      rw [subtreeSign_child_clean_of_good hqD h hMem b br p P a d hClean hgd,
        subtreeSign_child_clean_of_good hqD h hMem b br p P a e hClean hge]
      have hEq (x : Fin 3) : (pathChild a x).1<3 ↔ a=0 := by
        change x.1+3*a.1<3 ↔ _
        have hx := x.2
        constructor
        · intro h'; exact Fin.ext (by omega)
        · intro h'; subst a; omega
      simp only [hEq]
    · change (frameTree hqD b br r (j+1) (by omega) (childPrefix p (pathChild a c))).pivotEvent
        t (fun loc => P loc ≠ .bI) k
      rw [subtreeErrorMask_child hqD h hMem b br p P a c] at hpath
      exact ih _ _ _ hpath k

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
