module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.CensusCoverage
import Mathlib.Tactic.Ring

/-!
# Framed unordered arcs in the projective plane

The three coordinate points belong to the fixed frame. Every remaining point
has a unique affine representative `(1,a,b)`. One of these is `(1,1,1)`.
The tests below are the determinants of triples involving zero, one or two
of the coordinate points, expanded along the coordinate rows.
-/

@[expose] public section

open Finset Matrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

def planeAffine (p : K9Point) : Fin 3 → K9 := ![1,decodeK9 p.1.val,decodeK9 p.2.val]

/-- The determinant of three affine point representatives, in difference form. -/
theorem affine_plane_det (p q r : K9Point) :
    (Matrix.of ![planeAffine p, planeAffine q, planeAffine r]).det =
      (decodeK9 q.1.val - decodeK9 p.1.val) * (decodeK9 r.2.val - decodeK9 p.2.val) -
      (decodeK9 r.1.val - decodeK9 p.1.val) * (decodeK9 q.2.val - decodeK9 p.2.val) := by
  simp [Matrix.det_fin_three, planeAffine]
  ring

/-- The three minors using one coordinate point respectively test the ratio,
second coordinate and first coordinate of two affine points. -/
theorem axis_plane_det (p q : K9Point) (i : Fin 3) :
    (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, planeAffine p, planeAffine q]).det =
      ![decodeK9 p.1.val * decodeK9 q.2.val - decodeK9 q.1.val * decodeK9 p.2.val,
        decodeK9 p.2.val - decodeK9 q.2.val, decodeK9 q.1.val - decodeK9 p.1.val] i := by
  fin_cases i <;> simp [Matrix.det_fin_three, planeAffine, Matrix.one_apply] <;> ring

/-- Five unordered affine labels, including the fourth frame point, for which
every geometric triple has nonzero determinant. The coordinate axes supply
the other three labels. -/
structure IsFramedPlaneArc (s : Finset K9Point) : Prop where
  card_eq : s.card = 5
  fixed : (1,1) ∈ s
  nonzero : ∀ p ∈ s, p.1 ≠ 0 ∧ p.2 ≠ 0
  distinct : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2
  ratio : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    mulCode9 p.1 q.2 ≠ mulCode9 q.1 p.2
  area : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p ≠ q → p ≠ r → q ≠ r →
    mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) ≠
      mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2)

private def planeCheck (k : List K9Point) : Bool :=
  decide (k.toFinset.card = 5 ∧ (1,1) ∈ k) &&
    k.all fun p => decide (p.1 ≠ 0 ∧ p.2 ≠ 0) && k.all fun q =>
      decide (p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ mulCode9 p.1 q.2 ≠ mulCode9 q.1 p.2) &&
      k.all fun r => decide (p ≠ q → p ≠ r → q ≠ r →
        mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) ≠
        mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2))

private theorem planeCheck_sound (k : List K9Point) (h : planeCheck k) :
    IsFramedPlaneArc k.toFinset := by
  simp only [planeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, List.mem_toFinset.mpr h.1.2, ?_, ?_, ?_, ?_⟩
  · simpa only [List.mem_toFinset] using fun p hp => (h.2 p hp).1
  · simp only [List.mem_toFinset]
    intro p hp q hq hne
    have H := ((h.2 p hp).2 q hq).1 hne
    exact ⟨H.1,H.2.1⟩
  · simp only [List.mem_toFinset]
    exact fun p hp q hq hne => (((h.2 p hp).2 q hq).1 hne).2.2
  · simp only [List.mem_toFinset]
    exact fun p hp q hq => ((h.2 p hp).2 q hq).2

private theorem codeMul_decode : ∀ p q : Fin 9,
    decodeK9 (mulCode9 p q).val = decodeK9 p.val * decodeK9 q.val := by decide
private theorem codeSub_decode : ∀ p q : Fin 9,
    decodeK9 (subCode9 p q).val = decodeK9 p.val - decodeK9 q.val := by decide

private theorem decode_inj : Function.Injective (fun p : Fin 9 => decodeK9 p.val) :=
  (show Function.LeftInverse encodeK9 (fun p : Fin 9 => decodeK9 p.val) from encodeK9_decodeK9).injective

/-- Noncollinearity in homogeneous coordinates. According to how many of the
three chosen points are coordinate points, the relevant determinant has zero,
one, or two coordinate rows. The three coordinate rows form the identity. -/
def PlaneTriplesIndependent (s : Finset K9Point) : Prop :=
  (∀ p ∈ s, ∀ i j : Fin 3, i ≠ j →
    (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, (1 : Matrix (Fin 3) (Fin 3) K9) j,
      planeAffine p]).det ≠ 0) ∧
  (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ i : Fin 3,
    (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, planeAffine p, planeAffine q]).det ≠ 0) ∧
  (∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p ≠ q → p ≠ r → q ≠ r →
    (Matrix.of ![planeAffine p, planeAffine q, planeAffine r]).det ≠ 0)

private theorem ne_zero_decode (x : Fin 9) : decodeK9 x.val ≠ 0 ↔ x ≠ 0 := by
  change decodeK9 x.val ≠ decodeK9 (0 : Fin 9).val ↔ _
  exact decode_inj.ne_iff

private theorem two_axis_iff (p : K9Point) :
    (∀ i j : Fin 3, i ≠ j →
      (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, (1 : Matrix (Fin 3) (Fin 3) K9) j,
        planeAffine p]).det ≠ 0) ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  constructor
  · intro h
    constructor
    · simpa [Matrix.det_fin_three, Matrix.one_apply, planeAffine, ne_zero_decode] using
        h 0 2 (by decide)
    · simpa [Matrix.det_fin_three, Matrix.one_apply, planeAffine, ne_zero_decode] using
        h 0 1 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.det_fin_three, Matrix.one_apply, planeAffine, ne_zero_decode]

private theorem one_axis_iff (p q : K9Point) :
    (∀ i : Fin 3,
      (Matrix.of ![(1 : Matrix (Fin 3) (Fin 3) K9) i, planeAffine p, planeAffine q]).det ≠ 0) ↔
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ mulCode9 p.1 q.2 ≠ mulCode9 q.1 p.2 := by
  have hc : mulCode9 p.1 q.2 ≠ mulCode9 q.1 p.2 ↔
      decodeK9 p.1.val * decodeK9 q.2.val ≠ decodeK9 q.1.val * decodeK9 p.2.val := by
    rw [← codeMul_decode, ← codeMul_decode]
    exact decode_inj.ne_iff.symm
  simp only [axis_plane_det]
  constructor
  · intro h
    exact ⟨(decode_inj.ne_iff.mp (sub_ne_zero.mp (h 2))).symm,
      decode_inj.ne_iff.mp (sub_ne_zero.mp (h 1)), hc.mpr (sub_ne_zero.mp (h 0))⟩
  · rintro ⟨h₁,h₂,h₃⟩ i
    fin_cases i
    · exact sub_ne_zero.mpr (hc.mp h₃)
    · exact sub_ne_zero.mpr (decode_inj.ne h₂)
    · exact sub_ne_zero.mpr (decode_inj.ne h₁.symm)

private theorem three_affine_iff (p q r : K9Point) :
    (Matrix.of ![planeAffine p, planeAffine q, planeAffine r]).det ≠ 0 ↔
    mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2) ≠
      mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2) := by
  rw [affine_plane_det, sub_ne_zero]
  simpa only [codeMul_decode, codeSub_decode] using (decode_inj.ne_iff
    (x := mulCode9 (subCode9 q.1 p.1) (subCode9 r.2 p.2))
    (y := mulCode9 (subCode9 r.1 p.1) (subCode9 q.2 p.2)))

/-- The finite-plane census predicates are precisely the projective determinant tests. -/
theorem framedPlaneArc_iff_determinants (s : Finset K9Point) :
    IsFramedPlaneArc s ↔ s.card = 5 ∧ (1,1) ∈ s ∧ PlaneTriplesIndependent s := by
  constructor
  · intro h
    refine ⟨h.card_eq,h.fixed,fun p hp => (two_axis_iff p).mpr (h.nonzero p hp), ?_, ?_⟩
    · intro p hp q hq hn
      exact (one_axis_iff p q).mpr ⟨(h.distinct p hp q hq hn).1,
        (h.distinct p hp q hq hn).2,h.ratio p hp q hq hn⟩
    · intro p hp q hq r hr hpq hpr hqr
      exact (three_affine_iff p q r).mpr (h.area p hp q hq r hr hpq hpr hqr)
  · rintro ⟨hc,hf,h1,h2,h3⟩
    refine ⟨hc,hf,fun p hp => (two_axis_iff p).mp (h1 p hp), ?_, ?_, ?_⟩
    · intro p hp q hq hn
      have hh := (one_axis_iff p q).mp (h2 p hp q hq hn)
      exact ⟨hh.1,hh.2.1⟩
    · exact fun p hp q hq hn => ((one_axis_iff p q).mp (h2 p hp q hq hn)).2.2
    · exact fun p hp q hq r hr hpq hpr hqr =>
        (three_affine_iff p q r).mp (h3 p hp q hq r hr hpq hpr hqr)

/-- Arbitrary unordered frames have a unique ordering by their first
coordinates. The resulting five affine points occur in the checked census. -/
theorem framedPlaneArc_mem {s : Finset K9Point} (h : IsFramedPlaneArc s) :
    ∃ k ∈ census9, k.toFinset = s := by
  classical
  let A := s.image Prod.fst
  have hinj : Set.InjOn Prod.fst (s : Set K9Point) := fun p hp q hq he =>
    Classical.byContradiction fun hn => (h.distinct p hp q hq hn).1 he
  have hA : A.card = 5 := (card_image_of_injOn hinj).trans h.card_eq
  let c := A.orderIsoOfFin hA
  have hex (i : Fin 5) : ∃ p ∈ s, p.1 = (c i).val := mem_image.mp (c i).property
  choose p hp hc using hex
  have hp_inj : Function.Injective p := fun i j he => c.injective (Subtype.ext
    ((hc i).symm.trans ((congrArg Prod.fst he).trans (hc j))))
  have hmono : StrictMono (fun i => (p i).1) := fun i j hi => by
    change (p i).1 < (p j).1
    rw [hc i, hc j]
    exact c.strictMono hi
  have hsur (x : K9Point) (hx : x ∈ s) : ∃ i, p i = x := by
    obtain ⟨i,hi⟩ := c.surjective ⟨x.1,mem_image_of_mem _ hx⟩
    exact ⟨i,hinj (hp i) hx ((hc i).trans (congrArg Subtype.val hi))⟩
  obtain ⟨i,hi⟩ := hsur _ h.fixed
  have hle := hmono.monotone (Fin.zero_le i)
  rw [hi] at hle
  have hfst : (p 0).1 = 1 := by
    have hn := (h.nonzero _ (hp 0)).1
    change (p 0).1 ≤ 1 at hle
    omega
  have hp0 : p 0 = (1,1) := hinj (hp 0) h.fixed hfst
  let a (i : Fin 5) := decodeK9 (p i).1.val
  let b (i : Fin 5) := decodeK9 (p i).2.val
  have ha0 : a 0 = 1 := by dsimp [a]; rw [hp0]; rfl
  have hb0 : b 0 = 1 := by dsimp [b]; rw [hp0]; rfl
  have hbi : Function.Injective b := fun i j he => by
    by_contra hn
    exact (h.distinct _ (hp i) _ (hp j) (hp_inj.ne hn)).2 (decode_inj he)
  have hs : StrictMono (encodeK9 ∘ a) := fun i j hij => by simpa only [Function.comp_apply, a, encodeK9_decodeK9] using hmono hij
  have hbz (i) : b i ≠ 0 := fun hz => (h.nonzero _ (hp i)).2
    (decode_inj (hz.trans (show (0:K9) = decodeK9 (0 : Fin 9).val by rfl)))
  have hh := sortedCensus_of_minors a b ha0 hb0 hbi hs hbz (fun i j hn he => by
    apply h.ratio _ (hp i) _ (hp j) (hp_inj.ne hn)
    apply decode_inj
    simpa only [codeMul_decode] using he) (fun i j k hij hik hjk he => by
    apply h.area _ (hp i) _ (hp j) _ (hp k) (hp_inj.ne hij) (hp_inj.ne hik) (hp_inj.ne hjk)
    apply decode_inj
    simpa only [codeMul_decode, codeSub_decode] using he)
  refine ⟨List.ofFn p, ?_, ?_⟩
  · simpa only [a,b,encodeK9_decodeK9, Prod.mk.eta] using hh
  · ext x
    simp only [List.mem_toFinset, List.mem_ofFn]
    exact ⟨fun ⟨i,he⟩ => he ▸ hp i, hsur x⟩


/-- Unordered framed plane sets encoded by a particular projective orbit. -/
def planeOrbitSets (r : Fin 2) : Finset (Finset K9Point) :=
  ((orbits9.filter (fun d => d.representative == r)).map (fun d => d.key.toFinset)).toFinset

private def planeKeys := orbits9.map K9Orbit.key
private def keySlice (offset size : ℕ) := (planeKeys.drop offset).take size

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem checked_0 : (keySlice 0 15).all planeCheck := by decide +kernel
private theorem checked_15 : (keySlice 15 15).all planeCheck := by decide +kernel
private theorem checked_30 : (keySlice 30 15).all planeCheck := by decide +kernel
private theorem checked_45 : (keySlice 45 15).all planeCheck := by decide +kernel
private theorem checked_60 : (keySlice 60 15).all planeCheck := by decide +kernel
private theorem checked_75 : (keySlice 75 15).all planeCheck := by decide +kernel
private theorem checked_90 : (keySlice 90 15).all planeCheck := by decide +kernel
private theorem checked_105 : (keySlice 105 15).all planeCheck := by decide +kernel
private theorem checked_120 : (keySlice 120 15).all planeCheck := by decide +kernel
private theorem checked_135 : (keySlice 135 15).all planeCheck := by decide +kernel
private theorem checked_150 : (keySlice 150 15).all planeCheck := by decide +kernel
private theorem checked_165 : (keySlice 165 15).all planeCheck := by decide +kernel
private theorem checked_180 : (keySlice 180 15).all planeCheck := by decide +kernel
private theorem checked_195 : (keySlice 195 15).all planeCheck := by decide +kernel
private theorem checked_210 : (keySlice 210 15).all planeCheck := by decide +kernel
private theorem checked_225 : (keySlice 225 15).all planeCheck := by decide +kernel
private theorem checked_240 : (keySlice 240 15).all planeCheck := by decide +kernel
private theorem checked_255 : (keySlice 255 15).all planeCheck := by decide +kernel
private theorem checked_270 : (keySlice 270 15).all planeCheck := by decide +kernel
private theorem checked_285 : (keySlice 285 15).all planeCheck := by decide +kernel
private theorem checked_300 : (keySlice 300 15).all planeCheck := by decide +kernel

private theorem allChecked : planeKeys.all planeCheck := by
  have he : planeKeys =
    keySlice 0 15 ++
    keySlice 15 15 ++
    keySlice 30 15 ++
    keySlice 45 15 ++
    keySlice 60 15 ++
    keySlice 75 15 ++
    keySlice 90 15 ++
    keySlice 105 15 ++
    keySlice 120 15 ++
    keySlice 135 15 ++
    keySlice 150 15 ++
    keySlice 165 15 ++
    keySlice 180 15 ++
    keySlice 195 15 ++
    keySlice 210 15 ++
    keySlice 225 15 ++
    keySlice 240 15 ++
    keySlice 255 15 ++
    keySlice 270 15 ++
    keySlice 285 15 ++
    keySlice 300 15 := by decide +kernel
  rw [he]
  simp only [List.all_append, checked_0, checked_15, checked_30, checked_45, checked_60, checked_75, checked_90, checked_105, checked_120, checked_135, checked_150, checked_165, checked_180, checked_195, checked_210, checked_225, checked_240, checked_255, checked_270, checked_285, checked_300, Bool.and_self]

/-- The two explicitly counted finite sets exhaust all unordered framed plane arcs. -/
theorem framedPlaneArc_iff (s : Finset K9Point) :
    IsFramedPlaneArc s ↔ ∃ r : Fin 2, s ∈ planeOrbitSets r := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := framedPlaneArc_mem h
    rw [census9_eq_orbitKeys, List.mem_map] at hk
    obtain ⟨d,hd,rfl⟩ := hk
    exact ⟨d.representative,List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨d,List.mem_filter.mpr ⟨hd, by simp⟩,rfl⟩)⟩
  · rintro ⟨r,hr⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    exact planeCheck_sound _ (List.all_eq_true.mp allChecked d.key
      (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,rfl⟩))

/-- Counting unordered plane sets gives 210 in the first orbit, 105 in the
second, and 315 distinct framed arcs in total. -/
theorem framedPlaneArc_counts :
    (planeOrbitSets 0).card = 210 ∧ (planeOrbitSets 1).card = 105 ∧
    (planeOrbitSets 0 ∪ planeOrbitSets 1).card = 315 := by decide +kernel

/-- There are 315 unordered framed plane arcs when noncollinearity is tested
by the determinants of their actual homogeneous coordinate representatives. -/
theorem card_framed_plane_arcs :
    Nat.card {s : Finset K9Point // s.card = 5 ∧ (1,1) ∈ s ∧ PlaneTriplesIndependent s} = 315 := by
  let U := planeOrbitSets 0 ∪ planeOrbitSets 1
  have he (s : Finset K9Point) :
      (s.card = 5 ∧ (1,1) ∈ s ∧ PlaneTriplesIndependent s) ↔ s ∈ U := by
    rw [← framedPlaneArc_iff_determinants, framedPlaneArc_iff]
    constructor
    · rintro ⟨r,hr⟩
      fin_cases r
      · exact mem_union_left _ hr
      · exact mem_union_right _ hr
    · intro hs
      rcases mem_union.mp hs with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
  have hc := Nat.card_congr (Equiv.subtypeEquivRight he)
  exact hc.trans (by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact framedPlaneArc_counts.2.2)

end TruthMines.ChowdhuryArcMatrixRankSeparation
