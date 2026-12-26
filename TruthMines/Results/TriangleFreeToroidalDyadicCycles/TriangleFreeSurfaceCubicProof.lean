module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceCharges
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceNeutralGeometry

/-!
# Closing the cubic case at nonnegative Euler characteristic

The realized discharging gives nonpositive charge on every entity.
Equality leaves exactly the incidences required by the cubic neutral
geometry, including the all-hexagonal case.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (R : CyclicNeighbors G)

theorem clean_pentagon_final_charge (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (f : R.Face) (hf : R.IsCleanPentagon f) :
    R.dartFinalCharge (Sum.inr f) = 4 -
      (R.faceLongDarts f).card * (if (R.faceLongDarts f).card = 1 then 4 else 2) -
      (if (R.faceLongDarts f).card = 0 then 5 else 0) := by
  rw [dartFinalCharge, R.directSend_face f hf, R.semiSend_face f hf, R.directGet_eq_sum, R.semiGet_eq_card,
    R.face_incoming_direct_zero_if_short f (by have := hf.1; omega),
    R.face_incoming_semi_zero_if_short hR hMin hNo3 hNo f (Or.inl hf.1)]
  norm_num [surfaceCharge, hf.1]

theorem clean_pentagon_nonpositive (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (f : R.Face) (hf : R.IsCleanPentagon f) : R.dartFinalCharge (Sum.inr f) ≤ 0 := by
  rw [R.clean_pentagon_final_charge hR hMin hNo3 hNo f hf]
  split <;> split <;> omega

theorem neutral_clean_pentagon_two_long (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (hSizes : ∀ g : R.Face, R.classFaceLength g = 5 ∨ R.classFaceLength g = 6 ∨ R.classFaceLength g = 7)
    (f : R.Face) (hf : R.IsCleanPentagon f) (hZero : R.dartFinalCharge (Sum.inr f) = 0) :
    (R.faceLongDarts f).card = 2 := by
  classical
  have hQ := R.clean_pentagon_final_charge hR hMin hNo3 hNo f hf
  rw [hZero] at hQ
  have h1 : (R.faceLongDarts f).card ≠ 1 := by
    intro hOne
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hOne
    have hMem := (R.mem_faceLongDarts f d).1 (by rw [hd]; simp)
    have hs := R.classFaceLength_of_class hMem.1
    have hDg := (R.classCubic_iff_isCubicFace hMem.1).1 hf.2
    have hOnly : (R.faceLongDarts (R.faceDartClass d)).card = 1 := by rwa [hMem.1]
    have hF := R.sole_long_receiver_not_7_9_11_12 hR d (hs.trans hf.1) hDg hMin hNo3 hNo hMem.2 hOnly
    have hl := hSizes (R.faceDartClass d.symm)
    change R.faceSize d.symm = 5 ∨ R.faceSize d.symm = 6 ∨ R.faceSize d.symm = 7 at hl
    have hLong := hMem.2
    have hN := hF.1
    omega
  by_cases h0 : (R.faceLongDarts f).card = 0
  · simp [h0] at hQ
  · simp [h0, h1] at hQ
    omega

theorem neutral_clean_pentagon_two_heptagons (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (hSizes : ∀ g : R.Face, R.classFaceLength g = 5 ∨ R.classFaceLength g = 6 ∨ R.classFaceLength g = 7)
    (f : R.Face) (hf : R.IsCleanPentagon f) (hZero : R.dartFinalCharge (Sum.inr f) = 0) :
    ∃ x y : R.Face, x ≠ y ∧ R.classFaceLength x = 7 ∧ R.classFaceLength y = 7 ∧
      R.ClassTouches f x ∧ R.ClassTouches f y ∧
      ∀ z, R.classFaceLength z = 7 → R.ClassTouches f z → z = x ∨ z = y := by
  classical
  obtain ⟨a, b, hNe, hTwo⟩ := Finset.card_eq_two.mp
    (R.neutral_clean_pentagon_two_long hR hMin hNo3 hNo hSizes f hf hZero)
  have ha := (R.mem_faceLongDarts f a).1 (by rw [hTwo]; simp)
  have hb := (R.mem_faceLongDarts f b).1 (by rw [hTwo]; simp)
  have hOppD (x : G.Dart) (hx : x ∈ R.faceLongDarts f) :
      R.classFaceLength (R.faceDartClass x.symm) = 7 := by
    have hL := ((R.mem_faceLongDarts f x).1 hx).2
    change 7 ≤ R.classFaceLength (R.faceDartClass x.symm) at hL
    have hS := hSizes (R.faceDartClass x.symm)
    omega
  refine ⟨R.faceDartClass a.symm, R.faceDartClass b.symm, ?_,
    hOppD a (by rw [hTwo]; simp), hOppD b (by rw [hTwo]; simp),
    ⟨a, ha.1, rfl⟩, ⟨b, hb.1, rfl⟩, ?_⟩
  · intro hE
    have hh := R.faceDartClass_eq_iff.1 (ha.1.trans hb.1.symm)
    have hLa := R.classFaceLength_of_class ha.1
    exact R.distinct_boundary_edges_have_distinct_opposite_faces hR (by have := hf.1; omega)
      hh hNe (R.faceDartClass_eq_iff.1 hE)
  · rintro z hz ⟨d, hd, he⟩
    have hZ := R.classFaceLength_of_class he
    have hM := (R.mem_faceLongDarts f d).2 ⟨hd, by omega⟩
    rw [hTwo, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact Or.inl he.symm
    · exact Or.inr he.symm

theorem neutral_heptagon_touches_pentagon (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (f : R.Face) (hf : R.classFaceLength f = 7) (hZero : R.dartFinalCharge (Sum.inr f) = 0) :
    ∃ p, R.classFaceLength p = 5 ∧ R.ClassTouches f p := by
  classical
  have hQ := R.heptagon_final_charge hR hMin hNo3 hNo f hf
  rw [hZero] at hQ
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (R.incomingDirect f).card by omega)
  have h := (R.mem_incomingDirect f d).1 hd
  exact ⟨R.faceDartClass d, h.1.1.1, d.symm, h.2, by rw [SimpleGraph.Dart.symm_symm]⟩

theorem cubic_polyhedral_nonnegative_euler_has_dyadic
    (d : G.Dart) (hR : R.IsPolyhedral) (hCubic : ∀ v, G.degree v = 3)
    (hNo3 : ¬ HasCycleLength G 3) (hEuler : 0 ≤ R.eulerCharacteristic) : HasShortDyadicCycle G := by
  classical
  let _ : Finite R.Face := Finite.of_surjective R.faceDartClass
    (fun f => ⟨R.repFaceDart f, R.repFaceDart_class f⟩)
  let _ : Fintype R.Face := Fintype.ofFinite _
  by_contra hNo
  have hMin (v : V) : 3 ≤ G.degree v := (hCubic v).ge
  have hClean (f : R.Face) (hP : R.classFaceLength f = 5) : R.IsCleanPentagon f :=
    ⟨hP, (R.isCubicFace_iff_degrees (R.repFaceDart f)).2 (fun v _ => hCubic v)⟩
  have hQ (a : V ⊕ R.Face) : R.dartFinalCharge a ≤ 0 := by
    cases a with
    | inl v =>
      simp [dartFinalCharge, R.directSend_vertex_zero, R.semiSend_vertex_zero, R.directGet_vertex_zero,
        R.semiGet_vertex_zero_of_cubic v (hCubic v), surfaceCharge, hCubic v]
    | inr f =>
      by_cases hf : R.classFaceLength f = 5
      · exact R.clean_pentagon_nonpositive hR hMin hNo3 hNo f (hClean f hf)
      · exact (R.nonpent_face_charge hR hMin hNo3 hNo f hf).1
  have hEuler' := R.sum_dartFinalCharge
  have hTotal : (∑ a, R.dartFinalCharge a) ≤ 0 := Finset.sum_nonpos (fun a _ => hQ a)
  have hTotalZero : (∑ a, R.dartFinalCharge a) = 0 := by omega
  have hZero := nonpositive_all_zero_of_total_zero R.dartFinalCharge hQ hTotalZero
  have hSizes (f : R.Face) : R.classFaceLength f = 5 ∨ R.classFaceLength f = 6 ∨ R.classFaceLength f = 7 := by
    have hLo := R.faceSize_at_least_five hR (R.repFaceDart f) hMin hNo3 (fun h => hNo (Or.inl h))
    have he := R.classFaceLength_of_class (R.repFaceDart_class f)
    by_cases hf : R.classFaceLength f = 5
    · exact Or.inl hf
    have hHi : R.classFaceLength f ≤ 7 := by
      by_contra! hp
      have ht := (R.nonpent_face_charge hR hMin hNo3 hNo f hf).2 hp
      have hZ := hZero (Sum.inr f)
      omega
    omega
  have hP (f : R.Face) (hf : R.classFaceLength f = 5) :=
    R.neutral_clean_pentagon_two_heptagons hR hMin hNo3 hNo hSizes f (hClean f hf) (hZero (Sum.inr f))
  apply hNo
  refine R.cubic_neutral_faces_has_short_dyadic d hR hCubic hNo3 hSizes ?_ ?_ ?_
  · intro a ha
    obtain ⟨x, y, hx, hx7, hy7, hTouchX, hTouchY, _⟩ := hP a ha
    exact ⟨x, y, hx, hx7, hy7, hTouchX, hTouchY⟩
  · intro a ha
    exact R.neutral_heptagon_touches_pentagon hR hMin hNo3 hNo a ha (hZero (Sum.inr a))
  · intro a b c e ha hb hc he hbT hcT heT hbc hbe hce
    obtain ⟨x, y, _, _, _, _, _, hAll⟩ := hP a ha
    rcases hAll b hb hbT with rfl | rfl <;>
      rcases hAll c hc hcT with rfl | rfl <;>
      rcases hAll e he heT with rfl | rfl <;> contradiction

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
