module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.EncoderCleanFrame

/-! Deterministic decoding of the *actual* transported encoder error in every
clean recursively good subtree. The incoming root Pauli can be arbitrary.
Only the tree's own fault rectangles, not its total spacetime volume, matter. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def subtreeIndex {L j r : ℕ} (h : j+r=L) (p : Fin (9^j)) (i : Fin (9^r)) : Fin (9^L) :=
  ⟨p.1*9^r+i.1,by
    rw [← h,Nat.pow_add]
    have hp := p.2
    have hi := i.2
    have hh := Nat.mul_le_mul_right (9^r) (show p.1+1≤9^j by omega)
    nlinarith⟩

def subtreeErrorMask {D L j r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (h : j+r=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^j)) (P : Fin D × Fin (2^D) → ABNBellLabel) : Qubits (Fin (9^r)) :=
  fun i => (prefixBellError (ftConcatVerifierLayersL false D L) P (6*L+2) (by omega)
    (ftConcatDataWire hqD b (finProdFinEquiv (br,subtreeIndex h p i)))).xBit

def subtreeEntryLabel {D L j r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (h : j+r=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^j)) (P : Fin D × Fin (2^D) → ABNBellLabel) : ABNBellLabel :=
  prefixBellError (ftConcatVerifierLayersL false D L) P (1+6*j) (by omega)
    (ftConcatDataWire hqD b (finProdFinEquiv (br,subtreeIndex h p ⟨0,by positivity⟩)))

theorem subtreeErrorMask_child {D L j r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (h : j+(r+1)=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^j)) (P : Fin D × Fin (2^D) → ABNBellLabel) (a c : Fin 3) :
    concatSubBlock (subtreeErrorMask hqD h hMem b br p P) a c =
      subtreeErrorMask hqD (show j+1+r=L by omega) hMem b br (childPrefix p (pathChild a c)) P := by
  funext i
  have he : subtreeIndex h p ⟨(3*a.1+c.1)*9^r+i.1,by
      rw [Nat.pow_succ]; have ha:=a.2; have hc:=c.2; have hi:=i.2; nlinarith⟩ =
      subtreeIndex (show j+1+r=L by omega) (childPrefix p (pathChild a c)) i := by
    apply Fin.ext
    change p.1*9^(r+1)+((3*a.1+c.1)*9^r+i.1) =
      (9*p.1+(c.1+3*a.1))*9^r+i.1
    rw [Nat.pow_succ]
    ring
  unfold concatSubBlock subtreeErrorMask
  rw [he]

theorem subtreeEntryLabel_child {D L j r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (h : j+(r+1)=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^j)) (P : Fin D × Fin (2^D) → ABNBellLabel) (k : Fin 9) :
    subtreeEntryLabel hqD (show j+1+r=L by omega) hMem b br (childPrefix p k) P =
      frameLabelsAt hqD (show j+1+r=L by omega) hMem b br p P 6 (by decide) k := by
  have ht : 1+6*(j+1)=1+6*j+6 := by omega
  have hi : subtreeIndex (show j+1+r=L by omega) (childPrefix p k) ⟨0,by positivity⟩ =
      shorStrideSubIdx (show j+1+r=L by omega) p k := by
    apply Fin.ext
    change (9*p.1+k.1)*9^r+0 = (9*p.1+k.1)*9^r
    simp
  unfold subtreeEntryLabel frameLabelsAt globalFrameLabels frameLabelSlice
  simp only [ht,hi]
  rfl

theorem subtreeEntryLabel_frame {D L j r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (h : j+(r+1)=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^j)) (P : Fin D × Fin (2^D) → ABNBellLabel) :
    subtreeEntryLabel hqD h hMem b br p P =
      frameLabelsAt hqD (show j+1+r=L by omega) hMem b br p P 0 (by decide) 0 := by
  have hi : subtreeIndex h p ⟨0,by positivity⟩ =
      shorStrideSubIdx (show j+1+r=L by omega) p 0 := by
    apply Fin.ext
    change p.1*9^(r+1)+0 = (9*p.1+0)*9^r
    rw [Nat.pow_succ]; ring
  unfold subtreeEntryLabel frameLabelsAt globalFrameLabels frameLabelSlice
  rw [hi]
  rfl

private theorem leafMask_eq_entry_of_good {D L j : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (h : j+0=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^j)) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (hg : ¬(frameTree hqD b br 0 j h p).bad (fun loc => P loc ≠ .bI)) :
    concatShorSign 0 (subtreeErrorMask hqD h hMem b br p P) =
      (subtreeEntryLabel hqD h hMem b br p P).xBit := by
  have hj : j=L := by omega
  subst j
  let i := subtreeIndex h p ⟨0,by positivity⟩
  have hi : i=p := by apply Fin.ext; simp [i,subtreeIndex]
  have hP : P (⟨6*L+1,hMem⟩,ftConcatDataWire hqD b (finProdFinEquiv (br,i))) = .bI := by
    by_contra hn
    apply hg
    change ∃ loc ∈ leafGlobalRegion hqD b br (Fin.cast _ p), P loc ≠ .bI
    refine ⟨_,mem_leafGlobalRegion.2 (Or.inl ⟨by simp,by simp,?_⟩),hn⟩
    rw [hi]
    congr 2
  change (prefixBellError (ftConcatVerifierLayersL false D L) P (6*L+2) (by omega)
    (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))).xBit =
      (prefixBellError (ftConcatVerifierLayersL false D L) P (1+6*L) (by omega)
        (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))).xBit
  have ht : 1+6*L=6*L+1 := by omega
  simp only [ht]
  let Q := fun u : Fin (2^D) => bellProductLabel (P (⟨6*L+1,hMem⟩,u))
    (prefixBellError (ftConcatVerifierLayersL false D L) P (6*L+1) (by omega) u)
  change (layerBellConj (ftConcatVerifierLayersL false D L ⟨6*L+1,hMem⟩) Q
    (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))).xBit =
      (prefixBellError (ftConcatVerifierLayersL false D L) P (6*L+1) (by omega)
        (ftConcatDataWire hqD b (finProdFinEquiv (br,i)))).xBit
  rw [layerBellConj_idle_wire _ _ _ (fun g hg _ => ftConcatVerifierLayersL_idle_mem hqD hMem g hg)]
  unfold Q
  rw [hP,bellProductLabel_bI_left]

private theorem majority_eq_of_pair_good (x : Fin 3 → Fin 2) (u : Fin 2)
    (h : ∀ a b, a≠b → x a=u ∨ x b=u) : maj3 (x 0) (x 1) (x 2)=u := by
  by_cases h0 : x 0=u
  · by_cases h1 : x 1=u
    · rw [h0,h1]
      generalize x 2=v
      fin_cases u <;> fin_cases v <;> decide
    · have h2 := (h 1 2 (by decide)).resolve_left h1
      rw [h0,h2]
      generalize x 1=v
      fin_cases u <;> fin_cases v <;> decide
  · have h1 := (h 0 1 (by decide)).resolve_left h0
    have h2 := (h 0 2 (by decide)).resolve_left h0
    rw [h1,h2]
    generalize x 0=v
    fin_cases u <;> fin_cases v <;> decide

private theorem pathChild_val_lt_3 (a c : Fin 3) : (pathChild a c).1<3 ↔ a=0 := by
  change c.1+3*a.1<3 ↔ _
  have hc := c.2
  constructor
  · intro h; exact Fin.ext (by omega)
  · intro h; subst a; omega

/-- The decoded physical X mask of every recursively good subtree equals
the inherited root X bit. It is neither a probabilistic assertion nor a
bounded total number-of-faults assertion. -/
theorem subtreeSign_of_good {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (P : Fin D × Fin (2^D) → ABNBellLabel) :
    ∀ r j (h : j+r=L) (p : Fin (9^j)),
    ¬(frameTree hqD b br r j h p).bad (fun loc => P loc ≠ .bI) →
    concatShorSign r (subtreeErrorMask hqD h hMem b br p P) =
      (subtreeEntryLabel hqD h hMem b br p P).xBit := by
  intro r
  induction r with
  | zero =>
    intro j h p hg
    exact leafMask_eq_entry_of_good hqD h hMem b br p P hg
  | succ r ih =>
    intro j h p hg
    have hClean : ¬∃ loc ∈ frameGlobalRegion hqD b br ⟨j,by omega⟩ p, P loc≠.bI := by
      intro hn
      apply hg
      exact Or.inl hn
    let u := (subtreeEntryLabel hqD h hMem b br p P).xBit
    have hgood (a c : Fin 3)
        (hc : ¬(frameTree hqD b br r (j+1) (by omega) (childPrefix p (pathChild a c))).bad
          (fun loc => P loc≠.bI)) :
        concatShorSign r (concatSubBlock (subtreeErrorMask hqD h hMem b br p P) a c) =
          if a=0 then u else 0 := by
      rw [subtreeErrorMask_child hqD h hMem b br p P a c, ih _ _ _ hc,
        subtreeEntryLabel_child hqD h hMem b br p P (pathChild a c),
        frameLabelsAt_six_clean_xBit hqD (show j+1+r=L by omega) hMem b br p P hClean,
        ←subtreeEntryLabel_frame hqD h hMem b br p P]
      simp only [pathChild_val_lt_3]
      rfl
    have hrow (a : Fin 3) :
        maj3
          (concatShorSign r (concatSubBlock (subtreeErrorMask hqD h hMem b br p P) a 0))
          (concatShorSign r (concatSubBlock (subtreeErrorMask hqD h hMem b br p P) a 1))
          (concatShorSign r (concatSubBlock (subtreeErrorMask hqD h hMem b br p P) a 2)) =
          if a=0 then u else 0 := by
      apply majority_eq_of_pair_good (fun c => concatShorSign r
        (concatSubBlock (subtreeErrorMask hqD h hMem b br p P) a c))
      intro c d hcd
      by_cases hc : (frameTree hqD b br r (j+1) (by omega) (childPrefix p (pathChild a c))).bad
          (fun loc => P loc≠.bI)
      · right
        apply hgood
        intro hd
        apply hg
        exact Or.inr ⟨pathChild a c,pathChild a d,
          fun he => hcd (Prod.mk.inj (finProdFinEquiv.injective he)).2,hc,hd⟩
      · exact Or.inl (hgood a c hc)
    change (∑ a : Fin 3, _) = u
    simp_rw [hrow]
    simp

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
