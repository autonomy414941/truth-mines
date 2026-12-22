module

public import TruthMines.RankedReconstruction.MarkedLift

/-!
# Marked reconstruction of a single barycentric subdivision

Nonconsecutive flag residues are squares; consecutive non-top residues are hexagons.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RankedReconstruction

variable {X Y V : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y] {n : ℕ}


section Flags

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A maximal flag in the downward closure of the n-element facets.
The rank of each nonempty face is its cardinality minus one. -/
structure IsMaximalFlag (F : Finset (Finset U)) (q : Fin n → Finset U) : Prop where
  card : ∀ i, (q i).card = i.val+1
  step : ∀ i j : Fin n, i.val+1=j.val → q i ⊆ q j
  facet : ∀ i : Fin n, i.val+1=n → q i ∈ F

abbrev MaximalFlag (F : Finset (Finset U)) (n : ℕ) :=
  {q : Fin n → Finset U // IsMaximalFlag F q}

noncomputable instance maximalFlagFintype (F : Finset (Finset U)) (n : ℕ) :
    Fintype (MaximalFlag F n) := Fintype.ofFinite _

variable {F : Finset (Finset U)}

private theorem flag_mono (t : MaximalFlag F n) (i j : Fin n) (h : i.val ≤ j.val) :
    t.val i ⊆ t.val j := by
  have aux : ∀ k : ℕ, ∀ u : Fin n, u.val=k → i.val≤u.val → t.val i ⊆ t.val u := by
    intro k
    induction k with
    | zero =>
      intro u hu hi
      have e : i=u := Fin.ext (by omega)
      rw [e]
    | succ k ih =>
      intro u hu hi
      by_cases h' : i.val=u.val
      · rw [Fin.ext h']
      · let v : Fin n := ⟨k,by omega⟩
        exact (ih v rfl (by change i.val≤k; omega)).trans
          (t.property.step v u (by change k+1=u.val; omega))
  exact aux j.val j rfl h

/-- The vertices of the barycentric facet are the nonempty faces in its flag. -/
def flagChart (t : MaximalFlag F n) : Fin n ↪ Finset U :=
  ⟨t.val,fun i j h => Fin.ext (by
    have he := congrArg Finset.card h
    rw [t.property.card,t.property.card] at he
    omega)⟩

private theorem flag_rank (t u : MaximalFlag F n) (i j : Fin n)
    (h : flagChart t i = flagChart u j) : i=j := by
  have e : (t.val i).card = (u.val j).card := congrArg Finset.card h
  rw [t.property.card,u.property.card] at e
  exact Fin.ext (by omega)

private def IsRankMove (i : Fin n) (t u : MaximalFlag F n) : Prop :=
  t.val i ≠ u.val i ∧ ∀ j, j ≠ i → t.val j = u.val j

private theorem rank_move_symm {i : Fin n} {t u : MaximalFlag F n}
    (h : IsRankMove i t u) : IsRankMove i u t :=
  ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩

private theorem rank_move_ridge {i : Fin n} {t u : MaximalFlag F n}
    (h : IsRankMove i t u) :
    chartFacet flagChart t ∩ chartFacet flagChart u =
      (chartFacet flagChart t).erase (flagChart t i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ht,hu⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_erase.mpr ⟨?_,ht⟩
    intro e
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hu
    have hij : i=j := flag_rank t u i j (e.symm.trans hj.symm)
    exact h.1 (e.symm.trans (hij ▸ hj).symm)
  · intro hx
    obtain ⟨hx,ht⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_inter.mpr ⟨ht,?_⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ht
    have hji : j ≠ i := fun e => hx (hj.symm.trans (congrArg (flagChart t) e))
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(h.2 j hji).symm.trans hj⟩

private theorem flag_ridge_move {i : Fin n} {t u : MaximalFlag F n}
    (h : chartFacet flagChart t ∩ chartFacet flagChart u =
      (chartFacet flagChart t).erase (flagChart t i)) : IsRankMove i t u := by
  constructor
  · intro e
    have hu : flagChart t i ∈ chartFacet flagChart u := by
      change t.val i ∈ chartFacet flagChart u
      rw [e]
      exact chart_mem flagChart u i
    have h' := Finset.mem_inter.mpr ⟨chart_mem flagChart t i,hu⟩
    rw [h] at h'
    exact (Finset.mem_erase.mp h').1 rfl
  · intro j hj
    have hm : flagChart t j ∈ chartFacet flagChart t ∩ chartFacet flagChart u := by
      rw [h]
      exact Finset.mem_erase.mpr ⟨fun e => hj ((flagChart t).injective e),chart_mem flagChart t j⟩
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hm).2
    have hkj : k=j := flag_rank u t k j hk
    exact (hkj ▸ hk).symm

private theorem one_more_label {A B : Finset U} (hsub : A ⊆ B) (hc : B.card = A.card+1) :
    ∃ x ∈ B \ A, B = insert x A := by
  have h : (B \ A).card = 1 := by rw [Finset.card_sdiff_of_subset hsub,hc]; omega
  obtain ⟨x,he⟩ := Finset.card_eq_one.mp h
  have hx : x ∈ B \ A := by rw [he]; simp
  refine ⟨x,hx,?_⟩
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hsub)
    (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2,hc])

private def lowerFace (t : MaximalFlag F n) (i : Fin n) : Finset U :=
  if hi : i.val = 0 then ∅ else t.val ⟨i.val-1,by omega⟩

private theorem lowerFace_card (t : MaximalFlag F n) (i : Fin n) :
    (lowerFace t i).card = i.val := by
  unfold lowerFace
  split
  · simp_all
  · rw [t.property.card]
    simp only [Fin.val_mk]
    omega

private theorem lowerFace_eq_prev (t : MaximalFlag F n) (j i : Fin n) (h : j.val+1=i.val) :
    lowerFace t i = t.val j := by
  unfold lowerFace
  rw [dif_neg (by omega : i.val ≠ 0)]
  have he : (⟨i.val-1,by omega⟩ : Fin n) = j := Fin.ext (by change i.val-1=j.val; omega)
  rw [he]

private theorem lowerFace_subset (t : MaximalFlag F n) (i : Fin n) : lowerFace t i ⊆ t.val i := by
  unfold lowerFace
  split
  · exact Finset.empty_subset _
  · apply flag_mono
    simp

private theorem lowerFace_same {t u : MaximalFlag F n} {i : Fin n}
    (he : ∀ j, j ≠ i → t.val j=u.val j) : lowerFace t i = lowerFace u i := by
  unfold lowerFace
  split
  · rfl
  · apply he
    intro e
    have h := congrArg Fin.val e
    simp at h
    omega

private theorem replace_flag
    (t : MaximalFlag F n) (i : Fin n) (A : Finset U)
    (hc : A.card = i.val+1)
    (hLo : lowerFace t i ⊆ A)
    (hHi : ∀ j : Fin n, i.val+1=j.val → A ⊆ t.val j)
    (hF : i.val+1=n → A ∈ F) :
    IsMaximalFlag F (Function.update t.val i A) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases e : j=i
    · subst j; simpa using hc
    · simpa [Function.update_of_ne e] using t.property.card j
  · intro j k hjk
    by_cases ej : j=i
    · subst j
      have ek : k≠i := fun e => by have := congrArg Fin.val e; omega
      simpa [Function.update_of_ne ek] using hHi k hjk
    · by_cases ek : k=i
      · subst k
        rw [lowerFace_eq_prev t j i hjk] at hLo
        simpa [Function.update_of_ne ej] using hLo
      · simpa [Function.update_of_ne ej,Function.update_of_ne ek] using t.property.step j k hjk
  · intro j hj
    by_cases ej : j=i
    · subst j; simpa using hF hj
    · simpa [Function.update_of_ne ej] using t.property.facet j hj

private theorem replace_is_move
    (t : MaximalFlag F n) (i : Fin n) (A : Finset U) (h : t.val i ≠ A)
    (hf : IsMaximalFlag F (Function.update t.val i A)) :
    IsRankMove i t ⟨Function.update t.val i A,hf⟩ := by
  refine ⟨by simpa using h,?_⟩
  intro j hj
  simp [Function.update_of_ne hj]

/-- Thinness of the original complex, before passing to maximal flags. -/
def ClosedOriginalRidges (F : Finset (Finset U)) (n : ℕ) : Prop :=
  ∀ f ∈ F, ∀ r ⊆ f, r.card=n-1 → ∃! g, g ∈ F ∧ r ⊆ g ∧ g ≠ f

private theorem flag_alt_top
    (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) (t : MaximalFlag F n) (i : Fin n)
    (hi : i.val+1=n) :
    ∃! u : MaximalFlag F n, IsRankMove i t u := by
  obtain ⟨A,⟨hA,hSub,hDiff⟩,hUnique⟩ :=
    hThin (t.val i) (t.property.facet i hi) (lowerFace t i) (lowerFace_subset t i) (by
      rw [lowerFace_card]; omega)
  have hflag : IsMaximalFlag F (Function.update t.val i A) :=
    replace_flag t i A (by rw [hUniform A hA,hi]) hSub
      (fun j _ => by omega) (fun _ => hA)
  refine ⟨⟨_,hflag⟩,replace_is_move t i A hDiff.symm hflag,?_⟩
  intro v hv
  have he : v.val i=A := hUnique _ ⟨v.property.facet i hi,by
    rw [lowerFace_same hv.2]; exact lowerFace_subset v i,hv.1.symm⟩
  apply Subtype.ext
  funext j
  by_cases hj : j=i
  · subst j; simpa using he
  · simpa [Function.update_of_ne hj] using (hv.2 j hj).symm

private theorem flag_alt_inner
    (t : MaximalFlag F n) (i : Fin n) (hi : i.val+1<n) :
    ∃! u : MaximalFlag F n, IsRankMove i t u := by
  let j : Fin n := ⟨i.val+1,hi⟩
  let L := lowerFace t i
  have hlo : L ⊆ t.val i := lowerFace_subset t i
  have hab : t.val i ⊆ t.val j := t.property.step i j rfl
  obtain ⟨y,hy,hB⟩ := one_more_label hab (by rw [t.property.card,t.property.card])
  let A := insert y L
  have hyL : y ∉ L := fun h => (Finset.mem_sdiff.mp hy).2 (hlo h)
  have hA : A.card=i.val+1 := by rw [Finset.card_insert_of_notMem hyL,lowerFace_card]
  have hAB : A ⊆ t.val j := Finset.insert_subset (Finset.mem_sdiff.mp hy).1 (hlo.trans hab)
  have hDiff : t.val i ≠ A := by
    intro e
    exact (Finset.mem_sdiff.mp hy).2 (e.symm ▸ Finset.mem_insert_self y L)
  have hflag : IsMaximalFlag F (Function.update t.val i A) :=
    replace_flag t i A hA (Finset.subset_insert _ _)
      (fun k hk => by rw [show k=j from Fin.ext hk.symm]; exact hAB)
      (fun _ => by omega)
  refine ⟨⟨_,hflag⟩,replace_is_move t i A hDiff hflag,?_⟩
  intro v hv
  have hji : j ≠ i := fun e => by have h := congrArg Fin.val e; change i.val+1=i.val at h; omega
  have hLV : L ⊆ v.val i := by
    change lowerFace t i ⊆ _
    rw [lowerFace_same hv.2]
    exact lowerFace_subset v i
  have hvB : v.val i ⊆ t.val j := by
    rw [hv.2 j hji]
    exact v.property.step i j rfl
  obtain ⟨z,hz,hzV⟩ := one_more_label hLV (by rw [v.property.card,lowerFace_card])
  have hzN : z ∉ t.val i := by
    intro he
    apply hv.1
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [hzV]
      exact Finset.insert_subset he hlo
    · rw [v.property.card,t.property.card]
  have hzB := hvB (Finset.mem_sdiff.mp hz).1
  rw [hB] at hzB
  have e : z=y := (Finset.mem_insert.mp hzB).resolve_right hzN
  apply Subtype.ext
  funext k
  by_cases hk : k=i
  · subst k
    have hh : v.val i=A := hzV.trans (by simp only [e]; rfl)
    simpa using hh
  · simpa [Function.update_of_ne hk] using (hv.2 k hk).symm

private theorem flag_alt (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) (i : Fin n) (t : MaximalFlag F n) :
    ∃! u : MaximalFlag F n, IsRankMove i t u := by
  by_cases hi : i.val+1=n
  · exact flag_alt_top hUniform hThin t i hi
  · exact flag_alt_inner t i (by omega)

private noncomputable def flagMove (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) (i : Fin n) (t : MaximalFlag F n) : MaximalFlag F n :=
  Classical.choose (flag_alt hUniform hThin i t).exists

private theorem flagMove_spec (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) (i : Fin n) (t : MaximalFlag F n) :
    IsRankMove i t (flagMove hUniform hThin i t) :=
  Classical.choose_spec (flag_alt hUniform hThin i t).exists

private theorem flagMove_eq (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) (i : Fin n) (t u : MaximalFlag F n)
    (h : IsRankMove i t u) :
    flagMove hUniform hThin i t = u :=
  (flag_alt hUniform hThin i t).unique (flagMove_spec hUniform hThin i t) h

private theorem flagMoves_involutive (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) (i : Fin n) :
    Function.Involutive (flagMove hUniform hThin i) :=
  fun t => flagMove_eq hUniform hThin i _ t (rank_move_symm (flagMove_spec hUniform hThin i t))

private theorem flagMoves_inj (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) (t : MaximalFlag F n) :
    Function.Injective (fun i => flagMove hUniform hThin i t) := by
  intro i j h
  change flagMove hUniform hThin i t = flagMove hUniform hThin j t at h
  by_contra hij
  have he := (flagMove_spec hUniform hThin j t).2 i hij
  rw [←h] at he
  exact (flagMove_spec hUniform hThin i t).1 he

private theorem flagThin (hn : 2 ≤ n) (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) :
    UniqueRidgeNeighbor (chartFacet (flagChart (F:=F) (n:=n))) n := by
  intro t u v hc he
  have hd : (chartFacet flagChart t \ chartFacet flagChart u).card=1 := by
    rw [Finset.card_sdiff,Finset.inter_comm,hc,chartFacet_card]
    omega
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hd
  have hmem : x ∈ chartFacet flagChart t := by
    have hm := Finset.mem_singleton_self x
    rw [←hx] at hm
    exact (Finset.mem_sdiff.mp hm).1
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
  have hU := omitting_erase hx
  rw [←hi] at hU
  have hV := he.symm.trans hU
  exact (flag_alt hUniform hThin i t).unique (flag_ridge_move hU) (flag_ridge_move hV)

private theorem flagMove_commute (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n)
    (r s : Fin n) (hg : r.val+1<s.val ∨ s.val+1<r.val)
    (t : MaximalFlag F n) :
    flagMove hUniform hThin r (flagMove hUniform hThin s t) =
      flagMove hUniform hThin s (flagMove hUniform hThin r t) := by
  let P := flagMove hUniform hThin s t
  let Q := flagMove hUniform hThin r t
  let A := Q.val r
  have hP := flagMove_spec hUniform hThin s t
  have hQ := flagMove_spec hUniform hThin r t
  have hrs : r≠s := fun e => by have h := congrArg Fin.val e; omega
  have hp (j : Fin n) (hn : j≠s) : t.val j = P.val j := hP.2 j hn
  have hq (j : Fin n) (hn : j≠r) : t.val j = Q.val j := hQ.2 j hn
  have hLQ : lowerFace Q r = lowerFace t r := (lowerFace_same hQ.2).symm
  have hLP : lowerFace P r = lowerFace t r := by
    unfold lowerFace
    split
    · rfl
    · symm
      apply hp
      intro e
      have hh := congrArg Fin.val e
      simp at hh
      omega
  have hLo : lowerFace P r ⊆ A := by
    rw [hLP,←hLQ]
    exact lowerFace_subset Q r
  have hHi (j : Fin n) (hj : r.val+1=j.val) : A ⊆ P.val j := by
    have hjs : j≠s := fun e => by have h := congrArg Fin.val e; omega
    have hjr : j≠r := fun e => by have h := congrArg Fin.val e; omega
    rw [←hp j hjs,hq j hjr]
    exact Q.property.step r j hj
  have hw := replace_flag P r A (Q.property.card r) hLo hHi (Q.property.facet r)
  let W : MaximalFlag F n := ⟨Function.update P.val r A,hw⟩
  have hPR : P.val r ≠ A := (hp r hrs).symm ▸ hQ.1
  have hW1 : IsRankMove r P W := replace_is_move P r A hPR hw
  have hW2 : IsRankMove s Q W := by
    refine ⟨?_,?_⟩
    · change Q.val s ≠ Function.update P.val r A s
      rw [Function.update_of_ne hrs.symm,← hq s hrs.symm]
      exact hP.1
    · intro j hjs
      change Q.val j = Function.update P.val r A j
      by_cases hjr : j=r
      · subst j; simp [A]
      · rw [Function.update_of_ne hjr,← hq j hjr,hp j hjs]
  exact (flagMove_eq hUniform hThin r P W hW1).trans
    (flagMove_eq hUniform hThin s Q W hW2).symm

private theorem differing_two_ranks (t u : MaximalFlag F n) (r s : Fin n)
    (hrs : r≠s) (hr : t.val r ≠ u.val r) (hs : t.val s ≠ u.val s) :
    (chartFacet flagChart t ∩ chartFacet flagChart u).card ≤ n-2 := by
  have hN (i : Fin n) (hi : t.val i ≠ u.val i) :
      flagChart t i ∉ chartFacet flagChart u := by
    intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    have hji : j=i := flag_rank u t j i hj
    exact hi ((hji ▸ hj).symm)
  have hSub : chartFacet flagChart t ∩ chartFacet flagChart u ⊆
      ((chartFacet flagChart t).erase (flagChart t r)).erase (flagChart t s) := by
    intro x hx
    have h := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => hN s hs (e ▸ h.2),
      Finset.mem_erase.mpr ⟨fun e => hN r hr (e ▸ h.2),h.1⟩⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨fun e => hrs.symm ((flagChart t).injective e),chart_mem flagChart t s⟩),
    Finset.card_erase_of_mem (chart_mem flagChart t r),chartFacet_card] at hCard
  omega

private theorem maximal_flag_squares (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) :
    DistantSquares (chartFacet (flagChart (F:=F) (n:=n))) (flagMove hUniform hThin) := by
  intro r s hg t
  let P := flagMove hUniform hThin s t
  let Q := flagMove hUniform hThin r t
  let W := flagMove hUniform hThin s Q
  have hP := flagMove_spec hUniform hThin s t
  have hQ := flagMove_spec hUniform hThin r t
  have hW := flagMove_spec hUniform hThin s Q
  have he := flagMove_commute hUniform hThin r s hg t
  have hrs : r≠s := fun e => by have h := congrArg Fin.val e; omega
  refine ⟨he,differing_two_ranks t W r s hrs ?_ ?_,
    differing_two_ranks P Q r s hrs ?_ ?_⟩
  · rw [←hW.2 r hrs]
    exact hQ.1
  · rw [hQ.2 s hrs.symm]
    exact hW.1
  · rw [←hP.2 r hrs]
    exact hQ.1
  · rw [←hQ.2 s hrs.symm]
    exact hP.1.symm

private theorem update_adjacent_flag_ranks
    (t : MaximalFlag F n) (l r : Fin n) (hlr : l.val+1=r.val)
    (hr : r.val+1<n) (P Q : Finset U)
    (hP : P.card=l.val+1) (hQ : Q.card=r.val+1)
    (hLo : lowerFace t l ⊆ P) (hM : P ⊆ Q)
    (hHi : ∀ j : Fin n, r.val+1=j.val → Q ⊆ t.val j) :
    IsMaximalFlag F (Function.update (Function.update t.val l P) r Q) := by
  have hlr' : l ≠ r := by intro e; have h := congrArg Fin.val e; omega
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hr' : i=r
    · subst i; simpa using hQ
    · by_cases hl' : i=l
      · subst i; simpa [Function.update_of_ne hr'] using hP
      · simpa [Function.update_of_ne hr',Function.update_of_ne hl'] using t.property.card i
  · intro i j hi
    by_cases sil : i=l
    · subst i
      have sjr : j=r := Fin.ext (by omega)
      subst j
      simpa [Function.update_of_ne hlr'] using hM
    · by_cases sir : i=r
      · subst i
        have sjr : j≠r := fun e => by have h := congrArg Fin.val e; omega
        have sjl : j≠l := fun e => by have h := congrArg Fin.val e; omega
        simpa [Function.update_of_ne sjr,Function.update_of_ne sjl] using hHi j hi
      · by_cases sjl : j=l
        · subst j
          rw [lowerFace_eq_prev t i l hi] at hLo
          simpa [Function.update_of_ne hlr',Function.update_of_ne sil,Function.update_of_ne sir] using hLo
        · have sjr : j≠r := fun e => sil (Fin.ext (by have h := congrArg Fin.val e; omega))
          simpa [Function.update_of_ne sil,Function.update_of_ne sir,Function.update_of_ne sjl,
            Function.update_of_ne sjr] using t.property.step i j hi
  · intro i hi
    have hil : i≠l := fun e => by have h := congrArg Fin.val e; omega
    have hir : i≠r := fun e => by have h := congrArg Fin.val e; omega
    simpa [Function.update_of_ne hil,Function.update_of_ne hir] using t.property.facet i hi

private theorem fin3_not_next : ∀ i : Fin 3, i ≠ i+1 := by decide
private theorem fin3_not_next_next : ∀ i : Fin 3, i ≠ (i+1)+1 := by decide

private theorem maximal_flag_hexagons (hUniform : ∀ A ∈ F, A.card=n)
    (hThin : ClosedOriginalRidges F n) :
    ConsecutiveHexagons (flagMove hUniform hThin) := by
  intro l r hlr hr t
  let h : Fin n := ⟨r.val+1,hr⟩
  let A := lowerFace t l
  have hlr' : l≠r := fun e => by have hh := congrArg Fin.val e; omega
  have hAL : A ⊆ t.val l := lowerFace_subset t l
  have hLR : t.val l ⊆ t.val r := t.property.step l r hlr
  have hRH : t.val r ⊆ t.val h := t.property.step r h rfl
  obtain ⟨x,hx,hX⟩ := one_more_label hAL (by rw [t.property.card,lowerFace_card])
  obtain ⟨y,hy,hY⟩ := one_more_label hLR (by rw [t.property.card,t.property.card,hlr])
  obtain ⟨z,hz,hZ⟩ := one_more_label hRH (by rw [t.property.card,t.property.card])
  have hZ' : t.val h = insert z (insert y (insert x A)) := by rw [hZ,hY,hX]
  have hxA := (Finset.mem_sdiff.mp hx).2
  have hyA : y ∉ A := fun e => (Finset.mem_sdiff.mp hy).2 (hAL e)
  have hzA : z ∉ A := fun e => (Finset.mem_sdiff.mp hz).2 (hLR (hAL e))
  have hxy : x ≠ y := fun e => (Finset.mem_sdiff.mp hy).2 (e ▸ (Finset.mem_sdiff.mp hx).1)
  have hxz : x ≠ z := fun e => (Finset.mem_sdiff.mp hz).2 (e ▸ hLR (Finset.mem_sdiff.mp hx).1)
  have hyz : y ≠ z := fun e => (Finset.mem_sdiff.mp hz).2 (e ▸ (Finset.mem_sdiff.mp hy).1)
  -- Initial flag R(0) adds x and y. The cyclic order is y,x,z.
  let a (i : Fin 3) : U := if i=0 then y else if i=1 then x else z
  have haA (i : Fin 3) : a i ∉ A := by
    fin_cases i <;> first | exact hyA | exact hxA | exact hzA
  have haH (i : Fin 3) : a i ∈ t.val h := by
    rw [hZ']
    fin_cases i <;> simp [a]
  have hInject : Function.Injective a := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hxy e).elim
    | exact (hxy e.symm).elim
    | exact (hxz e).elim
    | exact (hxz e.symm).elim
    | exact (hyz e).elim
    | exact (hyz e.symm).elim
  let P (i : Fin 3) := insert (a i) A
  let Q (i : Fin 3) := insert (a i) (P (i+1))
  have hPC (i : Fin 3) : (P i).card=l.val+1 := by
    change (insert (a i) (lowerFace t l)).card=l.val+1
    rw [Finset.card_insert_of_notMem (haA i),lowerFace_card]
  have hQC (i : Fin 3) : (Q i).card=r.val+1 := by
    have hm : a i ∉ P (i+1) := by
      simp [P,haA i,show a i ≠ a (i+1) from fun e => fin3_not_next i (hInject e)]
    change (insert (a i) (P (i+1))).card=r.val+1
    rw [Finset.card_insert_of_notMem hm,hPC,hlr]
  have hBig (i : Fin 3) (j : Fin n) (he : r.val+1=j.val) : Q i ⊆ t.val j := by
    have hj : j=h := Fin.ext he.symm
    subst j
    exact Finset.insert_subset (haH i)
      (Finset.insert_subset (haH (i+1)) (hAL.trans (hLR.trans hRH)))
  have hPQ (i j : Fin 3) (he : j=i ∨ j=i+1) : P j ⊆ Q i := by
    rcases he with e|e
    · subst j
      exact Finset.insert_subset (Finset.mem_insert_self _ _)
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    · rw [e]; exact Finset.subset_insert _ _
  let make (i j : Fin 3) (he : j=i ∨ j=i+1) : MaximalFlag F n :=
    ⟨Function.update (Function.update t.val l (P j)) r (Q i),
      update_adjacent_flag_ranks t l r hlr hr (P j) (Q i)
        (hPC j) (hQC i) (Finset.subset_insert _ _) (hPQ i j he) (hBig i)⟩
  let L (i : Fin 3) := make i i (Or.inl rfl)
  let R (i : Fin 3) := make i (i+1) (Or.inr rfl)
  have hLo (i j : Fin 3) (he : j=i ∨ j=i+1) : (make i j he).val l = P j := by
    simp [make,Function.update_of_ne hlr']
  have hMi (i j : Fin 3) (he : j=i ∨ j=i+1) : (make i j he).val r = Q i := by
    simp [make]
  have hOther (i j : Fin 3) (he : j=i ∨ j=i+1) (k : Fin n) (hkl : k≠l) (hkr : k≠r) :
      (make i j he).val k = t.val k := by
    simp [make,Function.update_of_ne hkl,Function.update_of_ne hkr]
  have hR0 : R 0=t := by
    apply Subtype.ext
    funext k
    by_cases hkl : k=l
    · subst k
      rw [hLo 0 (0+1) (Or.inr rfl)]
      change insert (a 1) A=t.val l
      rw [show a 1=x from rfl]
      exact hX.symm
    · by_cases hkr : k=r
      · subst k
        rw [hMi 0 (0+1) (Or.inr rfl)]
        change insert (a 0) (insert (a 1) A)=t.val r
        rw [show a 0=y from rfl,show a 1=x from rfl,← hX]
        exact hY.symm
      · exact hOther 0 (0+1) (Or.inr rfl) k hkl hkr
  refine ⟨L,R,hR0,?_,?_⟩
  · intro i
    apply flagMove_eq hUniform hThin l _ _
    constructor
    · change (make i i (Or.inl rfl)).val l ≠ (make i (i+1) (Or.inr rfl)).val l
      rw [hLo i i (Or.inl rfl),hLo i (i+1) (Or.inr rfl)]
      intro e
      have he : a i ∈ P (i+1) := e ▸ Finset.mem_insert_self (a i) A
      exact fin3_not_next i (hInject ((Finset.mem_insert.mp he).resolve_right (haA i)))
    · intro j hj
      by_cases h' : j=r
      · subst j; change (make i i (Or.inl rfl)).val r = (make i (i+1) (Or.inr rfl)).val r; rw [hMi i i (Or.inl rfl),hMi i (i+1) (Or.inr rfl)]
      · change (make i i (Or.inl rfl)).val j = (make i (i+1) (Or.inr rfl)).val j
        rw [hOther i i (Or.inl rfl) j hj h',hOther i (i+1) (Or.inr rfl) j hj h']
  · intro i
    apply flagMove_eq hUniform hThin r _ _
    constructor
    · change (make i (i+1) (Or.inr rfl)).val r ≠ (make (i+1) (i+1) (Or.inl rfl)).val r
      rw [hMi i (i+1) (Or.inr rfl),hMi (i+1) (i+1) (Or.inl rfl)]
      intro e
      have he : a i ∈ Q (i+1) := e ▸ Finset.mem_insert_self (a i) (P (i+1))
      rcases Finset.mem_insert.mp he with e'|e'
      · exact fin3_not_next i (hInject e')
      · exact fin3_not_next_next i (hInject ((Finset.mem_insert.mp e').resolve_right (haA i)))
    · intro j hj
      by_cases h' : j=l
      · subst j; change (make i (i+1) (Or.inr rfl)).val l = (make (i+1) (i+1) (Or.inl rfl)).val l; rw [hLo i (i+1) (Or.inr rfl),hLo (i+1) (i+1) (Or.inl rfl)]
      · change (make i (i+1) (Or.inr rfl)).val j = (make (i+1) (i+1) (Or.inl rfl)).val j
        rw [hOther i (i+1) (Or.inr rfl) j h' hj,hOther (i+1) (i+1) (Or.inl rfl) j h' hj]


end Flags

/-- The uncolored facet-ridge graph of the indexed facets. -/
def indexedDual (f : V → Finset X) (n : ℕ) : SimpleGraph V where
  Adj t u := t≠u ∧ (f t ∩ f u).card=n-1
  symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The ordinary triangles of a link whose dimension is two. -/
def linkTriangles (G : Finset (Finset Y)) (C : Finset Y) : Finset (Finset Y) :=
  (G.filter (fun p => C ⊆ p)).image (fun p => p \ C)

/-- Finite data for the comparator. All conditions are ordinary
combinatorial manifold conditions; no colors or subdivision are specified. -/
structure ComparatorData (G : Finset (Finset Y)) (n : ℕ) : Prop where
  uniform : ∀ p ∈ G, p.card=n
  ridges : ClosedOriginalRidges G n
  stars : StarsJoined (fun p : ↑G => p.val) n
  links : ∀ p ∈ G, ∀ C ⊆ p, (p \ C).card=3 → TriangleSphereData (linkTriangles G C)

private theorem comparator_ridge_neighbor {G : Finset (Finset Y)}
    (hG : ComparatorData G n) (hn : 2≤n) :
    UniqueRidgeNeighbor (fun p : ↑G => p.val) n := by
  intro t u v hu he
  have hnot (p : ↑G) (hp : (t.val∩p.val).card=n-1) : p.val≠t.val := by
    intro e
    rw [e,Finset.inter_self,hG.uniform _ t.property] at hp
    omega
  obtain ⟨f,_,huni⟩ := hG.ridges t.val t.property (t.val∩u.val) Finset.inter_subset_left hu
  have hv : (t.val∩v.val).card=n-1 := by rw [←he,hu]
  have hsubv : t.val∩u.val ⊆ v.val := by rw [he]; exact Finset.inter_subset_right
  exact Subtype.ext ((huni u.val ⟨u.property,Finset.inter_subset_right,hnot u hu⟩).trans
    (huni v.val ⟨v.property,hsubv,hnot v hv⟩).symm)

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Marked reconstruction of one barycentric subdivision in every
dimension at least three, against an arbitrary manifold comparator. -/
theorem barycentric_marked_reconstruction
    (F : Finset (Finset U)) (G : Finset (Finset Y)) (hn : 4≤n)
    (hF : ∀ t ∈ F, t.card=n) (hFthin : ClosedOriginalRidges F n)
    (hFstar : StarsJoined (chartFacet (flagChart (F:=F) (n:=n))) n)
    (hG : ComparatorData G n)
    (g : indexedDual (chartFacet (flagChart (F:=F) (n:=n))) n ≃g
      indexedDual (fun p : ↑G => p.val) n) :
    ∃! e : UsedLabel (chartFacet (flagChart (F:=F) (n:=n))) ≃
        UsedLabel (fun t : MaximalFlag F n => (g t).val),
      RealizesMarking (chartFacet (flagChart (F:=F) (n:=n))) (fun t => (g t).val) e := by
  let f (t : MaximalFlag F n) := (g t).val
  let move := flagMove hF hFthin
  have hSR : ExactRidges (flagChart (F:=F)) move :=
    fun r t => rank_move_ridge (flagMove_spec hF hFthin r t)
  have hStable : ∀ r i : Fin n, i≠r → ∀ t, flagChart t i=flagChart (move r t) i :=
    fun r i e t => (flagMove_spec hF hFthin r t).2 i e
  have hinj : Function.Injective f := fun _ _ h => g.injective (Subtype.ext h)
  have hThin : UniqueRidgeNeighbor f n := by
    intro t u v h1 h2
    exact g.injective (comparator_ridge_neighbor hG (by omega) (g t) (g u) (g v) h1 h2)
  have hSame (t u : MaximalFlag F n) : (chartFacet flagChart t ∩ chartFacet flagChart u).card=n-1 ↔
      (f t∩f u).card=n-1 := by
    by_cases e : t=u
    · subst u
      rw [Finset.inter_self,Finset.inter_self,chartFacet_card,hG.uniform _ (g t).property]
    · have e' : g t ≠ g u := fun h => e (g.injective h)
      have he : (g.toEquiv t ≠ g.toEquiv u ∧ ((g t).val∩(g u).val).card=n-1) ↔
          (t≠u ∧ (chartFacet flagChart t∩chartFacet flagChart u).card=n-1) :=
        g.map_rel_iff
      simpa [e,e',f] using he.symm
  have hStar : StarsJoined f n := by
    intro x t u hxt hxu
    have hPath := hG.stars x (g t) (g u) hxt hxu
    have pull {a b : ↑G}
        (p : Relation.ReflTransGen (StarStep (fun q : ↑G => q.val) n x) a b) :
        Relation.ReflTransGen (StarStep f n x) (g.symm a) (g.symm b) := by
      induction p with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hz ih =>
        exact ih.tail (by simpa [StarStep,f] using hz)
    simpa using pull hPath
  have hImage : Finset.univ.image f = G := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
      exact (g t).property
    · intro hx
      exact Finset.mem_image.mpr ⟨g.symm ⟨x,hx⟩,Finset.mem_univ _,by simp [f]⟩
  have hLinks (t : MaximalFlag F n) (C : Finset Y) (hC : C ⊆ f t)
      (h3 : (f t \ C).card=3) :
      TriangleSphereData (((Finset.univ.image f).filter fun p => C ⊆ p).image fun p => p \ C) := by
    rw [hImage]
    exact hG.links _ (g t).property C hC h3
  exact ranked_graph_reconstruction flagChart f move (by omega) (fun t => hG.uniform _ (g t).property)
    hinj hSR (flagMoves_involutive hF hFthin) (flagMoves_inj hF hFthin)
    (flagThin (by omega) hF hFthin) hThin hStable hSame
    (maximal_flag_squares hF hFthin) (maximal_flag_hexagons hF hFthin)
    hFstar hStar hLinks

/-- Finite-kernel statement of marked barycentric reconstruction. -/
def TargetConjecture : Prop :=
  ∀ (n a b : ℕ) (F : Finset (Finset (Fin a))) (G : Finset (Finset (Fin b))),
    4≤n → (∀ t ∈ F, t.card=n) → ClosedOriginalRidges F n →
    StarsJoined (chartFacet (flagChart (F:=F) (n:=n))) n →
    ComparatorData G n →
    ∀ g : indexedDual (chartFacet (flagChart (F:=F) (n:=n))) n ≃g
      indexedDual (fun p : ↑G => p.val) n,
      ∃! e : UsedLabel (chartFacet (flagChart (F:=F) (n:=n))) ≃
          UsedLabel (fun t : MaximalFlag F n => (g t).val),
        RealizesMarking (chartFacet (flagChart (F:=F) (n:=n))) (fun t => (g t).val) e

theorem barycentric_reconstruction : TargetConjecture :=
  fun _ _ _ F G hn hF hR hStar hG g => barycentric_marked_reconstruction F G hn hF hR hStar hG g

#print axioms barycentric_reconstruction

end TruthMines.RankedReconstruction
