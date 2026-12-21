module

public import TruthMines.ShortLinkReconstruction.AnchoredStars
public import TruthMines.ShortLinkReconstruction.CornerGluing
public import TruthMines.ShortLinkReconstruction.FaceDirections

/-!
# Global consistency when there is no zero-carrier edge
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

omit [Fintype U] in
theorem actual_tetra_shape {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hNZ : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).Nonempty)
    (t : ↑S.facets) :
    (∀ a b : ↑t.val, actualDirection g t a b = 0) ∨
    ∃ x : ↑t.val, (∀ a, a ≠ x → actualDirection g t a x = 1) ∧
      ∀ a b, a ≠ x → b ≠ x → actualDirection g t a b = 0 := by
  classical
  have hcard : Fintype.card ↑t.val = 4 := by rw [Fintype.card_coe, S.tetCard _ t.property]
  let Q : Fin 4 ≃ ↑t.val := (Fintype.equivFinOfCardEq hcard).symm
  let d (i j : Fin 4) := actualDirection g t (Q i) (Q j)
  have hDistinct (i j : Fin 4) (h : i ≠ j) : Q i ≠ Q j := fun eq => h (Q.injective eq)
  have hShape (i j k : Fin 4) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k) :
      FaceDirectionShape d i j k :=
    actual_face_direction_shape g hFS hB hNZ t (Q i) (Q j) (Q k)
      (hDistinct i j hi) (hDistinct i k hj) (hDistinct j k hk)
  have hLocal : TetraDirectionShape d := tetra_direction_shape d
    (fun i => by simp [d, actualDirection])
    (fun i j h => actual_direction_flip g hFS hNZ t (Q i) (Q j) (hDistinct i j h))
    (hShape 0 1 2 (by decide) (by decide) (by decide)) (hShape 0 1 3 (by decide) (by decide) (by decide))
    (hShape 0 2 3 (by decide) (by decide) (by decide)) (hShape 1 2 3 (by decide) (by decide) (by decide))
  rcases hLocal with hAll | ⟨x, hx, hRest⟩
  · left
    intro a b
    obtain ⟨i, rfl⟩ := Q.surjective a
    obtain ⟨j, rfl⟩ := Q.surjective b
    exact hAll i j
  · right
    refine ⟨Q x, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, rfl⟩ := Q.surjective a
      exact hx i (fun h => ha (congrArg Q h))
    · intro a b ha hb
      obtain ⟨i, rfl⟩ := Q.surjective a
      obtain ⟨j, rfl⟩ := Q.surjective b
      exact hRest i j (fun h => ha (congrArg Q h)) (fun h => hb (congrArg Q h))

omit [Fintype U] in
/-- All nontrivial arrows in the singleton type aim at this corner. -/
def ActualSingleton {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (t : ↑S.facets) (x : U) : Prop :=
  ∃ hx : x ∈ t.val, ∀ a : ↑t.val, a.val ≠ x → actualDirection g t a ⟨x, hx⟩ = 1

omit [Fintype U] in
theorem actual_arrow_carrier_one {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (hNZ : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).Nonempty)
    (t : ↑S.facets) (a b : ↑t.val) (h : actualDirection g t a b = 1) :
    (edgeCarrier g {a.val, b.val}).card = 1 := by
  obtain ⟨hne, hc, _⟩ := actual_arrow_mem g t a b h
  have he := corner_pair_is_edge S t a b hne
  have hPos := Finset.card_pos.mpr (hNZ {a.val, b.val} he)
  have hLe := marked_edge_carrier_le_two g hFS {a.val, b.val} he
  omega

omit [Fintype U] in
theorem singleton_crosses_ridge {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hNZ : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).Nonempty)
    {t s : ↑S.facets} (hAdj : (facetGraph S.facets).Adj t s) (x : U)
    (ht : ActualSingleton g t x) (hs : x ∈ s.val) : ActualSingleton g s x := by
  classical
  obtain ⟨hx, hh⟩ := ht
  let r := t.val ∩ s.val
  have hxr : x ∈ r := Finset.mem_inter.mpr ⟨hx, hs⟩
  have hc : (r.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxr, show r.card = 3 from hAdj.2]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ r.erase x := by simp [he]
  have hb : b ∈ r.erase x := by simp [he]
  have asub := Finset.mem_inter.mp (Finset.mem_erase.mp ha).2
  have bsub := Finset.mem_inter.mp (Finset.mem_erase.mp hb).2
  let a' : ↑s.val := ⟨a, asub.2⟩
  let b' : ↑s.val := ⟨b, bsub.2⟩
  let x' : ↑s.val := ⟨x, hs⟩
  have na : a' ≠ x' := fun h => (Finset.mem_erase.mp ha).1 (congrArg Subtype.val h)
  have nb : b' ≠ x' := fun h => (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h)
  have hCa := actual_arrow_carrier_one g hFS hNZ t ⟨a, asub.1⟩ ⟨x, hx⟩ (hh _ (Finset.mem_erase.mp ha).1)
  have hCb := actual_arrow_carrier_one g hFS hNZ t ⟨b, bsub.1⟩ ⟨x, hx⟩ (hh _ (Finset.mem_erase.mp hb).1)
  have ha0 : actualDirection g s a' x' ≠ 0 := fun h =>
    (by decide : (1 : ℕ) ≠ 2) (hCa.symm.trans ((actual_direction_zero_iff g s a' x' na).mp h))
  have hb0 : actualDirection g s b' x' ≠ 0 := fun h =>
    (by decide : (1 : ℕ) ≠ 2) (hCb.symm.trans ((actual_direction_zero_iff g s b' x' nb).mp h))
  rcases actual_tetra_shape g hFS hB hNZ s with h | ⟨y, hR, hO⟩
  · exact (ha0 (h a' x')).elim
  have hY : y = x' := by
    by_contra hy
    have ay : a' = y := by by_contra e; exact ha0 (hO _ _ e (fun e => hy e.symm))
    have byy : b' = y := by by_contra e; exact hb0 (hO _ _ e (fun e => hy e.symm))
    exact hab (congrArg Subtype.val (ay.trans byy.symm))
  subst y
  exact ⟨hs, fun a ha => hR a (fun e => ha (congrArg Subtype.val e))⟩

omit [Fintype U] in
theorem singleton_labels_cross_ridge {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S)
    (hNZ : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).Nonempty)
    {t s : ↑S.facets} (hAdj : (facetGraph S.facets).Adj t s) (x : U)
    (ht : ActualSingleton g t x) (hs : ActualSingleton g s x)
    (hxt : x ∈ t.val) (hxs : x ∈ s.val) :
    (canonicalCorner g t ⟨x, hxt⟩).val = (canonicalCorner g s ⟨x, hxs⟩).val := by
  classical
  let r := t.val ∩ s.val
  have hxr : x ∈ r := Finset.mem_inter.mpr ⟨hxt, hxs⟩
  have hc : (r.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxr, show r.card = 3 from hAdj.2]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (r.erase x).card by rw [hc]; decide)
  have ah := Finset.mem_erase.mp ha
  have haI := Finset.mem_inter.mp ah.2
  obtain ⟨_, ht'⟩ := ht
  obtain ⟨_, hs'⟩ := hs
  have hT := ht' ⟨a, haI.1⟩ ah.1
  have hS := hs' ⟨a, haI.2⟩ ah.1
  have h1 := actual_arrow_carrier_one g hFS hNZ t _ _ hT
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  have htV := (actual_arrow_mem g t _ _ hT).2.2
  have hsV := (actual_arrow_mem g s _ _ hS).2.2
  rw [hv, Finset.mem_singleton] at htV hsV
  exact htV.trans hsV.symm

theorem no_actual_singleton {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hNZ : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).Nonempty)
    (t : ↑S.facets) (x : U) : ¬ ActualSingleton g t x := by
  classical
  intro hT
  obtain ⟨hx, hxAll⟩ := hT
  let R : Set ↑S.facets := {q | ({x} : Finset U) ⊆ q.val}
  let G := (facetGraph S.facets).induce R
  have hConn : G.Connected := S.vertexLinkConnected x
  let t' : ↑R := ⟨t, Finset.singleton_subset_iff.mpr hx⟩
  let obs (q : ↑R) := ActualSingleton g q.val x
  have obsStep ⦃a b : ↑R⦄ (h : G.Adj a b) : obs a = obs b :=
    propext ⟨fun hA => singleton_crosses_ridge g hFS hB hNZ h x hA (Finset.singleton_subset_iff.mp b.property),
      fun hB' => singleton_crosses_ridge g hFS hB hNZ h.symm x hB' (Finset.singleton_subset_iff.mp a.property)⟩
  have hAll (q : ↑R) : obs q := (constant_on_connected G hConn obs obsStep t' q) ▸ (show obs t' from ⟨hx, hxAll⟩)
  let lab (q : ↑R) := (canonicalCorner g q.val ⟨x, Finset.singleton_subset_iff.mp q.property⟩).val
  have labStep ⦃a b : ↑R⦄ (h : G.Adj a b) : lab a = lab b :=
    singleton_labels_cross_ridge g hFS hNZ h x (hAll a) (hAll b) _ _
  have hAnchor (q : ↑S.facets) (hq : x ∈ q.val) : (canonicalCorner g q ⟨x, hq⟩).val = lab t' :=
    constant_on_connected G hConn lab labStep ⟨q, Finset.singleton_subset_iff.mpr hq⟩ t'
  have hCard : (t.val.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, S.tetCard _ t.property]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (t.val.erase x).card by rw [hCard]; decide)
  obtain ⟨hne, hyt⟩ := Finset.mem_erase.mp hy
  have ha := hxAll ⟨y, hyt⟩ hne
  have hc := actual_arrow_carrier_one g hFS hNZ t _ _ ha
  have he : ({x, y} : Finset U) ∈ faces S.facets 2 :=
    corner_pair_is_edge S t ⟨x, hx⟩ ⟨y, hyt⟩ (fun h => hne (congrArg Subtype.val h.symm))
  have hPair : ({y, x} : Finset U) = {x, y} := by ext z; simp [or_comm]
  exact anchored_edge_not_one g hFS hB x y hne he (lab t') hAnchor (hPair ▸ hc)

/-- The complete nonzero-carrier branch, with no residual topological
assumption beyond the marked 4/6 closed-manifold model. -/
theorem marked_no_zero_reconstruction {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hNZ : ∀ e ∈ faces S.facets 2, (edgeCarrier g e).Nonempty) :
    ∃! e : U ≃ V, ∀ t : ↑S.facets, (g t).val = t.val.map e.toEmbedding := by
  apply marked_lifts_of_all_edges_recovered g
  intro e he
  obtain ⟨t, ht, h2⟩ := Finset.mem_biUnion.mp he
  obtain ⟨hes, hec⟩ := Finset.mem_powersetCard.mp h2
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hec
  let t' : ↑S.facets := ⟨t, ht⟩
  let a' : ↑t'.val := ⟨a, hes (by simp [heq])⟩
  let b' : ↑t'.val := ⟨b, hes (by simp [heq])⟩
  rcases actual_tetra_shape g hFS hB hNZ t' with h | ⟨x, hx, _⟩
  · rw [heq]
    exact (actual_direction_zero_iff g t' a' b' (fun e => hab (congrArg Subtype.val e))).mp (h a' b')
  · exact (no_actual_singleton g hFS hB hNZ t' x ⟨x.property, fun a ha =>
      hx a (fun e => ha (congrArg Subtype.val e))⟩).elim

#print axioms no_actual_singleton
#print axioms marked_no_zero_reconstruction

end TruthMines.ShortLinkReconstruction
