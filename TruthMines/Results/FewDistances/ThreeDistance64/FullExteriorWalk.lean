module

public import TruthMines.Results.FewDistances.ThreeDistance64.ExteriorWalk
public import TruthMines.Results.FewDistances.ThreeDistance64.FullPhaseWalk
public import TruthMines.Results.FewDistances.ThreeDistance64.ConvexTraversal

/-! # Strictly convex exterior targets give their complete oriented hexagonal walk -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {T : Finset E} {S : Set E}
variable {α β R : ℝ} {lam : Fin 3 → ℝ}

theorem ExteriorPatch.hex_targets_strictly_convex (F : ExteriorPatch P U D S T R)
    (B : BipyramidBalance P U D lam α β) (C : AxialChart P U D) :
    let p := C.hexProjected (fun _ => 0)
    Set.InjOn p (T : Set E) ∧
      ∀ y∈T.image p,y∉convexHull ℝ ((↑(T.image p) : Set (ℝ × ℝ))\{y}) := by
  classical
  let g := C.projected (fun _ => 0)
  let p := C.hexProjected (fun _ => 0)
  have h0 : ∑ _i : Fin 3,(0:ℝ)=0 := by simp
  have hU (i : Fin 3) : 0 < lam i-α*0 := by simpa only [mul_zero,sub_zero] using B.base_pos i
  have hD (i : Fin 3) : 0 < lam i+β*0 := by simpa only [mul_zero,add_zero] using B.base_pos i
  have hI' : Set.InjOn g (T : Set E) := F.injectiveOn_projection B C (fun _ => 0) h0 hU hD
  have hI : Set.InjOn p (T : Set E) :=
    fun x hx y hy he => hI' hx hy (hexAxesMap_injective he)
  refine ⟨hI,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have he : (↑(T.image p) : Set (ℝ × ℝ))\{p x}=p '' ((T.erase x : Finset E) : Set E) := by
    ext y
    constructor
    · rintro ⟨hy,hn⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨z,Finset.mem_erase.mpr ⟨fun hh => hn (Set.mem_singleton_iff.mpr (congrArg p hh)),hz⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
      exact ⟨Finset.mem_image_of_mem _ hz,fun hh => hn (hI hz hx (Set.mem_singleton_iff.mp hh))⟩
  have hh : p '' ((T.erase x : Finset E) : Set E)=hexAxesMap '' (g '' ((T.erase x : Finset E) : Set E)) :=
    by
      change (hexAxesMap ∘ g) '' ((T.erase x : Finset E) : Set E)=_
      rw [Set.image_image]
      rfl
  rw [he,hh,← hexAxesMap.image_convexHull]
  rintro ⟨z,hz,heq⟩
  exact F.projected_not_mem_other_hull B C (fun _ => 0) h0 hU hD hx
    ((hexAxesMap_injective heq) ▸ hz)

private theorem exterior_cycle_turn (π : E →ₗ[ℝ] (ℝ × ℝ)) (a b c : E) :
    projectedArea (π (c-b)) (π (a-b))=projectedArea (π (b-a)) (π (c-a)) := by
  simp only [map_sub]
  exact planarTurn_cycle (π a) (π b) (π c)

/-- The complete cyclic walk includes a repeat of its first edge so
that the closing turn is part of the ordinary gap sequence. -/
theorem ExteriorPatch.exists_full_exterior_walk
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β) (C : AxialChart P U D)
    (hT : T.card=48) :
    ∃ W : ExteriorWalk C T 48, W.marks 48=W.marks 0 ∧ W.marks 49=W.marks 1 ∧
      W.phase 48=W.phase 0+6 ∧
      ∀ a b c : ℕ,a < b → b < c → c < 48 →
        0 < projectedArea (C.hexProjected (fun _ => 0) (W.marks b-W.marks a))
          (C.hexProjected (fun _ => 0) (W.marks c-W.marks a)) := by
  classical
  let π := C.hexProjected (fun _ => 0)
  let T' := T.image π
  have hTn : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hπ,hExt⟩ := F.hex_targets_strictly_convex B C
  obtain ⟨q,L,J,hL,hJ,hAb,hBd,hK,hPos⟩ :=
    exists_planar_sweep_key T' (hTn.image π) hExt
  let f := planarShear q
  let K (x : E) := chordTraversalKey L J (f (π x))
  let x (e : E) := (π e).1+q*(π e).2
  have hXI : Set.InjOn x (T : Set E) := fun a ha b hb he =>
    hπ ha hb (hAb (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) he)
  have hKi : Set.InjOn K (T : Set E) := fun a ha b hb he =>
    hπ ha hb (hK (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) he)
  have hx (a : E) (ha : a∈T) : L.1 ≤ x a ∧ x a ≤ J.1 :=
    hBd (π a) (Finset.mem_image_of_mem _ ha)
  obtain ⟨A,hAm,hAK⟩ := exists_monotone_target_enumeration T K hKi 47 (by omega)
  have hm (i : ℕ) (hi : i < 48) : A i∈T := hAm i (by omega)
  have hInd : Set.InjOn A ((Finset.range 48 : Finset ℕ) : Set ℕ) := by
    intro i hi j hj he
    have h₁ := Finset.mem_range.mp hi
    have h₂ := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact ((hAK i j h (by omega)).ne (congrArg K he)).elim
    · exact h
    · exact ((hAK j i h (by omega)).ne (congrArg K he.symm)).elim
  have hSurj (u : E) (hu : u∈T) : ∃ i < 48,A i=u := by
    let W := (Finset.range 48).image A
    have hW : W⊆T := by intro u hu; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu; exact hm i (Finset.mem_range.mp hi)
    have hc : W.card=48 := by
      change ((Finset.range 48).image A).card=48
      rw [Finset.card_image_of_injOn hInd,Finset.card_range]
    have he : W=T := Finset.eq_of_subset_of_card_le hW (by rw [hT,hc])
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show u∈W from by simpa only [he] using hu)
    exact ⟨i,Finset.mem_range.mp hi,rfl⟩
  obtain ⟨l,hl,hl'⟩ := Finset.mem_image.mp hL
  obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp hJ
  obtain ⟨aL,haL,hLa⟩ := Finset.mem_image.mp hl
  obtain ⟨aJ,haJ,hJa⟩ := Finset.mem_image.mp hu
  have hL' : f (π aL)=L := (congrArg f hLa).trans hl'
  have hJ' : f (π aJ)=J := (congrArg f hJa).trans hu'
  have hXleft : x aL=L.1 := congrArg Prod.fst hL'
  have hXright : x aJ=J.1 := congrArg Prod.fst hJ'
  have hLJ : L.1 < J.1 := by
    by_contra! h
    have hX₀ := hx (A 0) (hm 0 (by decide))
    have hX₁ := hx (A 1) (hm 1 (by decide))
    have H := hXI (hm 0 (by decide)) (hm 1 (by decide)) (by linarith only [h,hX₀.1,hX₀.2,hX₁.1,hX₁.2])
    exact (hAK 0 1 (by decide) (by decide)).ne (congrArg K H)
  have hKeyLeft : K aL=L.1 := by
    unfold K
    rw [hL',chordTraversalKey]
    simp [chordPointAt]
  have hKeyRight : K aJ=J.1 := by
    unfold K
    rw [hJ',chordTraversalKey]
    simp [chordPointAt,div_self (sub_ne_zero.mpr hLJ.ne')]
  have hKmin (a : E) (ha : a∈T) : L.1 ≤ K a := by
    have hX := hx a ha
    unfold K chordTraversalKey
    split_ifs
    · change L.1 ≤ 2*J.1+1-x a
      linarith only [hLJ,hX.2]
    · exact hX.1
  have hKlo (a : E) (ha : a∈T) (h : K a ≤ J.1) : K a=x a := by
    unfold K chordTraversalKey at h ⊢
    split_ifs at h ⊢ with hu
    · change 2*J.1+1-x a ≤ J.1 at h
      linarith only [h,(hx a ha).2]
    · rfl
  have hKhi (a : E) (ha : a∈T) (h : J.1 < K a) : K a=2*J.1+1-x a := by
    unfold K chordTraversalKey at h ⊢
    split_ifs at h ⊢ with hu
    · rfl
    · change J.1 < x a at h
      linarith only [h,(hx a ha).2]
  obtain ⟨iL,hiL,hAL⟩ := hSurj aL haL
  have hK0 : K (A 0)=L.1 := by
    apply le_antisymm _ (hKmin _ (hm 0 (by decide)))
    by_cases he : iL=0
    · rw [he] at hAL
      rw [hAL,hKeyLeft]
    · have hh := hAK 0 iL (by omega) (by omega)
      rw [hAL,hKeyLeft] at hh
      exact hh.le
  have hX0 : x (A 0)=L.1 := (hKlo _ (hm 0 (by decide)) (hK0.trans_le hLJ.le)).symm.trans hK0
  obtain ⟨cut,hcut,hCutMark⟩ := hSurj aJ haJ
  have hCutK : K (A cut)=J.1 := by rw [hCutMark,hKeyRight]
  have hCutX : x (A cut)=J.1 := by rw [hCutMark,hXright]
  have hCutPos : 0 < cut := by
    by_contra! h
    have he : cut=0 := by omega
    rw [he,hK0] at hCutK
    exact hLJ.ne hCutK
  have hUp (i : ℕ) (hi : i < cut) : x (A i) < x (A (i+1)) := by
    have h₁ : K (A i) ≤ J.1 := (hAK i cut hi (by omega)).le.trans_eq hCutK
    have h₂ : K (A (i+1)) ≤ J.1 := by
      rcases lt_or_eq_of_le (show i+1 ≤ cut from hi) with h|h
      · exact (hAK (i+1) cut h (by omega)).le.trans_eq hCutK
      · rw [h,hCutK]
    have H := hAK i (i+1) (by omega) (by omega)
    rwa [hKlo _ (hm i (by omega)) h₁,hKlo _ (hm (i+1) (by omega)) h₂] at H
  have hDown (i : ℕ) (hi : cut ≤ i) (hi' : i+1 < 48) : x (A (i+1)) < x (A i) := by
    have h₁ : J.1 < K (A (i+1)) := hCutK.symm.trans_lt (hAK cut (i+1) (by omega) (by omega))
    rcases lt_or_eq_of_le hi with h|he
    · have h₂ : J.1 < K (A i) := hCutK.symm.trans_lt (hAK cut i h (by omega))
      have hh := hAK i (i+1) (by omega) (by omega)
      rw [hKhi _ (hm i (by omega)) h₂,hKhi _ (hm (i+1) hi') h₁] at hh
      linarith only [hh]
    · have hXi : x (A i)=J.1 := by rw [← he,hCutX]
      rw [hXi]
      apply lt_of_le_of_ne (hx (A (i+1)) (hm (i+1) hi')).2
      exact fun h => (hAK i (i+1) (by omega) (by omega)).ne
        (congrArg K (hXI (hm (i+1) hi') (hm i (by omega)) (h.trans hXi.symm)).symm)
  have hCloseX : x (A 0) < x (A 47) := by
    apply lt_of_le_of_ne (hX0.trans_le (hx _ (hm 47 (by decide))).1)
    exact fun h => (hAK 0 47 (by decide) le_rfl).ne (congrArg K (hXI (hm 0 (by decide)) (hm 47 (by decide)) h))
  have hOrdered (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < 48) :
      0 < projectedArea (π (A b-A a)) (π (A c-A a)) := by
    have H := hPos (π (A a)) (Finset.mem_image_of_mem _ (hm a (by omega)))
      (π (A b)) (Finset.mem_image_of_mem _ (hm b (by omega))) (π (A c))
      (Finset.mem_image_of_mem _ (hm c hc)) (hAK a b hab (by omega)) (hAK b c hbc (by omega))
    simpa only [planarTurn,← map_sub] using H
  let marks (i : ℕ) := A (i%48)
  let d (i : ℕ) := marks (i+1)-marks i
  let w : ℝ × ℝ := (q,-1)
  have hW : w≠0 := fun he => by have hh := congrArg Prod.snd he; norm_num [w] at hh
  have hMark (i : ℕ) (hi : i < 48) : marks i=A i := by unfold marks; rw [Nat.mod_eq_of_lt hi]
  have h48 : marks 48=A 0 := rfl
  have h49 : marks 49=A 1 := rfl
  have hForm (a b : E) : projectedArea w (π (b-a))=x b-x a := by
    rw [map_sub]
    change q*((π b).2-(π a).2)-(-1)*((π b).1-(π a).1)=_
    unfold x
    ring
  have hDir (i : ℕ) (hi : i < 48) :
      (i < cut → 0 < projectedArea w (π (d i))) ∧ (cut ≤ i → projectedArea w (π (d i)) < 0) := by
    change (i < cut → 0 < projectedArea w (π (marks (i+1)-marks i))) ∧ _
    unfold d
    rw [hForm,hMark i hi]
    by_cases h : i+1 < 48
    · rw [hMark (i+1) h]
      exact ⟨fun hh => sub_pos.mpr (hUp i hh),fun hh => sub_neg.mpr (hDown i hh h)⟩
    · have he : i=47 := by omega
      rw [he,h48]
      exact ⟨fun hh => (by omega : False).elim,fun _ => sub_neg.mpr hCloseX⟩
  have hNe (i : ℕ) (hi : i ≤ 48) : π (d i)≠0 := by
    by_cases h : i < 48
    · intro he
      have hz : projectedArea w (π (d i))=0 := by rw [he]; simp [projectedArea]
      by_cases h' : i < cut
      · linarith only [(hDir i h).1 h',hz]
      · linarith only [(hDir i h).2 (by omega),hz]
    · have he : i=48 := by omega
      have he' : d 48=d 0 := rfl
      rw [he,he']
      intro he
      have H := (hDir 0 (by decide)).1 hCutPos
      rw [he,projectedArea] at H
      norm_num at H
  have hO (i : ℕ) (hi : i < 48) : 0 < projectedArea (π (marks (i+1)-marks i)) (π (marks (i+2)-marks i)) := by
    by_cases hh : i+2 < 48
    · rw [hMark i hi,hMark (i+1) (by omega),hMark (i+2) hh]
      exact hOrdered i (i+1) (i+2) (by omega) (by omega) hh
    · rcases (show i=46 ∨ i=47 by omega) with rfl|rfl
      · rw [hMark 46 (by decide),hMark 47 (by decide),h48,exterior_cycle_turn π (A 0) (A 46) (A 47)]
        exact hOrdered 0 46 47 (by decide) (by decide) (by decide)
      · rw [hMark 47 (by decide),h48,h49,← exterior_cycle_turn π (A 47) (A 0) (A 1)]
        exact hOrdered 0 1 47 (by decide) (by decide) (by decide)
  have hPos' (i : ℕ) (hi : i < 48) : 0 < projectedArea (π (d i)) (π (d (i+1))) := by
    have he : marks (i+2)-marks i=d i+d (i+1) := by unfold d; abel
    have H := hO i hi
    change 0 < projectedArea (π (d i)) _ at H
    rw [he,map_add,projectedArea_add_right,show projectedArea (π (d i)) (π (d i))=0 by
      unfold projectedArea; ring,zero_add] at H
    exact H
  let ray (i : ℕ) := π (C.normalizedHexEdge (d i))
  have hR (i : ℕ) : ray i=C.edgeScale (d i) • π (d i) := by unfold ray AxialChart.normalizedHexEdge; rw [map_smul]
  have hSc (i : ℕ) (hi : i ≤ 48) : 0 < C.edgeScale (d i) := C.edgeScale_pos (hNe i hi)
  have hGauge (i : ℕ) (hi : i < 48) : planarHexGauge (ray i)=1 := C.normalizedHexEdge_gauge (hNe i hi.le)
  have hA (i : ℕ) (hi : i < 48) : 0 < projectedArea (ray i) (ray (i+1)) := by
    rw [hR,hR,projectedArea_smul_both]
    exact mul_pos (mul_pos (hSc i hi.le) (hSc (i+1) hi)) (hPos' i hi)
  have hFirst (i : ℕ) (hi : i < cut) : 0 < projectedArea w (ray i) := by
    rw [hR i,show w=(1:ℝ) • w by simp,projectedArea_smul_both,one_mul]
    exact mul_pos (hSc _ (by omega)) ((hDir i (by omega)).1 hi)
  have hLast (i : ℕ) (hi : i < 48) (hh : cut ≤ i) : projectedArea w (ray i) < 0 := by
    rw [hR i,show w=(1:ℝ) • w by simp,projectedArea_smul_both,one_mul]
    exact mul_neg_of_pos_of_neg (hSc i hi.le) ((hDir i hi).2 hh)
  have hRay48 : ray 48=ray 0 := rfl
  have hClose : 0 < projectedArea (ray 47) (ray 0) := hRay48 ▸ hA 47 (by decide)
  obtain ⟨φ,hφ,hClosed,hAdvance,hLift,hLift48⟩ :=
    exists_full_turn_phase_walk hW ray 48 cut hCutPos hcut hGauge hFirst hLast (fun i hi => hA i (by omega)) hClose
  have hLift' (i : ℕ) (hi : i ≤ 48) : liftedHexPhase (φ i)=ray i := by
    rcases lt_or_eq_of_le hi with h|rfl
    · exact hLift i h
    · exact hLift48.trans hRay48.symm
  refine ⟨⟨marks,φ,fun i _ => hm _ (Nat.mod_lt _ (by decide)),hφ,hAdvance,hNe,hLift',hO⟩,?_⟩
  refine ⟨rfl,rfl,hClosed,?_⟩
  intro a b c hab hbc hc
  change 0 < projectedArea (π (marks b-marks a)) (π (marks c-marks a))
  rw [hMark a (by omega),hMark b (by omega),hMark c hc]
  exact hOrdered a b c hab hbc hc

end TruthMines.FewDistances.ThreeDistance64
