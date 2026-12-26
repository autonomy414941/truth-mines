module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceMixedCharges

/-!
# Geometry forced by zero charge at a noncubic vertex

A degree-four neutral vertex has exactly two incident pentagons and
both send to it. Thus a pentagon has at most one noncubic vertex. A
neutral heptagon cannot meet a noncubic pentagon along an edge: the two
clean pentagons already sending to the heptagon make three disjoint
detours, of total length sixteen.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (R : CyclicNeighbors G) [Fintype R.Face]

noncomputable def pentagonsAt (v : V) : Finset R.Face := by
  classical
  exact Finset.univ.filter (fun f => R.classFaceLength f = 5 ∧ R.ClassHasVertex f v)

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
theorem mem_pentagonsAt (v : V) (f : R.Face) :
    f ∈ R.pentagonsAt v ↔ R.classFaceLength f = 5 ∧ R.ClassHasVertex f v := by
  classical
  simp [pentagonsAt]

theorem neutral_high_receives_all_incident_pentagons (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    {v : V} (hv : 4 ≤ G.degree v) (hZero : R.finalCharge (Sum.inl v) = 0) :
    R.incomingDirty v = R.pentagonsAt v := by
  classical
  obtain ⟨hDegree, hCount, _⟩ := R.neutral_high_vertex_data hR hMin hNo3 hNo hv hZero
  have hBound := R.pentagons_and_semis_at_vertex_fit hR hMin hNo3 hNo v (R.pentagonsAt v)
    (fun f hf => (R.mem_pentagonsAt v f).1 hf)
  have hSub : R.incomingDirty v ⊆ R.pentagonsAt v := by
    intro f hf
    have h := R.incomingDirty_spec hf
    exact (R.mem_pentagonsAt v f).2 ⟨h.1, h.2.1⟩
  exact Finset.eq_of_subset_of_card_le hSub (by omega)

theorem neutral_pentagon_other_vertices_cubic (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (hZero : ∀ a, R.finalCharge a = 0) (f : R.Face) (hf : R.classFaceLength f = 5)
    {v w : V} (hv : 4 ≤ G.degree v) (hvw : v ≠ w) (hV : R.ClassHasVertex f v)
    (hW : R.ClassHasVertex f w) : G.degree w = 3 := by
  by_contra hn
  have hw : 4 ≤ G.degree w := by have := hMin w; omega
  have htV := R.neutral_high_receives_all_incident_pentagons hR hMin hNo3 hNo hv (hZero (Sum.inl v))
  have htW := R.neutral_high_receives_all_incident_pentagons hR hMin hNo3 hNo hw (hZero (Sum.inl w))
  have hMV : f ∈ R.incomingDirty v := htV.symm ▸ (R.mem_pentagonsAt v f).2 ⟨hf, hV⟩
  have hMW : f ∈ R.incomingDirty w := htW.symm ▸ (R.mem_pentagonsAt w f).2 ⟨hf, hW⟩
  exact hvw (Sum.inl.inj (((R.mem_incomingDirty v f).1 hMV).2.symm.trans ((R.mem_incomingDirty w f).1 hMW).2))

theorem neutral_mixed_face_sizes (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (hZero : ∀ a, R.finalCharge a = 0) (f : R.Face) :
    R.classFaceLength f = 5 ∨ R.classFaceLength f = 6 ∨ R.classFaceLength f = 7 := by
  have hLo := R.faceSize_at_least_five hR (R.repFaceDart f) hMin hNo3 (fun h => hNo (Or.inl h))
  have hEq := R.classFaceLength_of_class (R.repFaceDart_class f)
  by_cases hP : R.classFaceLength f = 5
  · exact Or.inl hP
  have hHi : R.classFaceLength f ≤ 7 := by
    by_contra! h
    have hS := (R.nonpent_face_charge hR hMin hNo3 hNo f hP).2 h
    have hz := hZero (Sum.inr f)
    rw [R.finalCharge_nondirty_face f (fun h => hP h.1)] at hz
    omega
  omega

theorem neutral_heptagon_receives_two (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (f : R.Face) (hf : R.classFaceLength f = 7) (hZero : R.finalCharge (Sum.inr f) = 0) :
    (R.incomingDirect f).card = 2 := by
  rw [R.finalCharge_nondirty_face f (fun h => by have := h.1; omega),
    R.heptagon_final_charge hR hMin hNo3 hNo f hf] at hZero
  omega

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [Fintype R.Face] in
theorem boundary_detours_of_pentagon_subset (hR : R.IsPolyhedral)
    (hNo8 : ¬ HasCycleLength G 8) (f : R.Face) (hMin : 3 ≤ R.classFaceLength f)
    (s : Finset G.Dart) (hS : ∀ x ∈ s, R.faceSize x = 5 ∧ R.faceDartClass x.symm = f)
    (hClean : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R.IsCubicFace a ∨ R.IsCubicFace b) :
    HasCycleLength G (R.classFaceLength f + 3 * s.card) := by
  classical
  let d := R.repFaceDart f
  have hSize : R.faceSize d = R.classFaceLength f := R.classFaceLength_of_class (R.repFaceDart_class f)
  let pick : G.Dart → Bool := fun e => decide (e.symm ∈ s)
  have hPick {e : G.Dart} : pick e = true ↔ e.symm ∈ s := by simp [pick]
  have hS' : ((R.faceCycleWalk d).darts.filter pick).toFinset = s.image SimpleGraph.Dart.symm := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_image, hPick]
    constructor
    · exact fun h => ⟨e.symm, h.2, e.symm_symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hC := R.faceDartClass_eq_iff.1 ((R.repFaceDart_class f).trans (hS w hw).2.symm)
      obtain ⟨i, hi⟩ := R.exists_faceDart_of_sameCycle (d := d) (by omega) hC
      exact ⟨by rw [R.faceCycleWalk_darts, List.mem_ofFn]; exact ⟨i, hi⟩,
        by simpa only [SimpleGraph.Dart.symm_symm] using hw⟩
  have hSymm : Function.Injective (SimpleGraph.Dart.symm : G.Dart → G.Dart) := (reverseDart (G := G)).injective
  have hCount : (R.faceCycleWalk d).darts.countP pick = s.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((R.faceCycleWalk_darts_nodup hR d).filter pick),
      hS', Finset.card_image_of_injective _ hSymm]
  rw [← hSize, ← hCount]
  apply R.boundary_pentagon_detours_cycle hR d (by omega) pick
  · intro e _ hpe
    exact (hS e.symm (hPick.1 hpe)).1
  · intro e he g hg hne hpe hpg v hv hw
    have hme := hPick.1 hpe
    have hmg := hPick.1 hpg
    have hDe := R.mem_faceCycleWalk_darts_sameCycle he
    have hDg := R.mem_faceCycleWalk_darts_sameCycle hg
    have hLen := R.faceSize_sameCycle hDe
    have hs := R.distinct_boundary_edges_have_distinct_opposite_faces hR (by omega)
      (hDe.symm.trans hDg) hne
    rcases hClean e.symm hme g.symm hmg (fun h => hne (hSymm h)) with hce | hcg
    · exact R.clean_pentagon_avoids_other_pentagon hR hNo8 (hS _ hme).1 (hS _ hmg).1 hce hs v hv hw
    · exact R.clean_pentagon_avoids_other_pentagon hR hNo8 (hS _ hmg).1 (hS _ hme).1 hcg
        (fun h => hs h.symm) v hw hv

theorem neutral_heptagon_avoids_dirty_pentagon (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (f : R.Face) (hf : R.classFaceLength f = 7) (hZero : R.finalCharge (Sum.inr f) = 0)
    (p : R.Face) (hp : R.IsDirtyPentagon p) : ¬ R.ClassTouches p f := by
  classical
  rintro ⟨d, hd, he⟩
  let D := R.incomingDirect f
  let s := insert d D
  have hN : d ∉ D := by
    intro h
    have hC := ((R.mem_incomingDirect f d).1 h).1.1.2
    exact hp.2 (hd ▸ hC)
  have hCard : s.card = 3 := by
    rw [show s = insert d D from rfl, Finset.card_insert_of_notMem hN]
    exact congrArg (fun k : ℕ => k + 1) (R.neutral_heptagon_receives_two hR hMin hNo3 hNo f hf hZero)
  have hS (x : G.Dart) (hx : x ∈ s) : R.faceSize x = 5 ∧ R.faceDartClass x.symm = f := by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨(R.classFaceLength_of_class hd).trans hp.1, he⟩
    · have hh := (R.mem_incomingDirect f x).1 hx
      exact ⟨hh.1.1.1, hh.2⟩
  have hCleanD (x : G.Dart) (hx : x ∈ D) : R.IsCubicFace x :=
    (R.classCubic_iff_isCubicFace rfl).1 ((R.mem_incomingDirect f x).1 hx).1.1.2
  have hClean (a : G.Dart) (ha : a ∈ s) (b : G.Dart) (hb : b ∈ s) (hab : a ≠ b) :
      R.IsCubicFace a ∨ R.IsCubicFace b := by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · exact False.elim (hab rfl)
      · exact Or.inr (hCleanD b hb)
    · exact Or.inl (hCleanD a ha)
  have h16 := R.boundary_detours_of_pentagon_subset hR (fun h => hNo (Or.inr (Or.inl h))) f
    (by omega) s hS hClean
  rw [hf, hCard] at h16
  exact hNo (Or.inr (Or.inr h16))

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
