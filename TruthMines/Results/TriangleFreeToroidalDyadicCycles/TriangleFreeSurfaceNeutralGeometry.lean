module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceNeighborGaps
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceNeutralFans

/-!
# Cubic neutral polyhedral maps have a short dyadic cycle

The geometric invariants of the face fans are proved from the rotation
system. The counting input is exactly the saturated pentagon/heptagon
incidence properties, before the final all-hexagon case.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (R : CyclicNeighbors G)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem slot_dart_class (a : R.Face) (i : ℕ) :
    R.faceDartClass (R.faceDart i (R.repFaceDart a)) = a :=
  (R.faceDartClass_eq_iff.2 (R.faceDart_sameCycle i (R.repFaceDart a))).symm.trans (R.repFaceDart_class a)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem turns_match_positions (hR : R.IsPolyhedral) (a : R.Face) {n : ℕ}
    (hSize : R.classFaceLength a = n) (i j : Fin n) (k : ℕ)
    (h : R.faceDart k (R.faceDart i.val (R.repFaceDart a)) = R.faceDart j.val (R.repFaceDart a)) :
    j.val = (i.val + k) % n := by
  rw [R.faceDart_add] at h
  have hs := (R.classFaceLength_of_class (R.repFaceDart_class a)).trans hSize
  have hi := i.isLt
  have hp := R.faceIndex_mod_eq_of_vertex_eq hR (R.repFaceDart a) (by omega)
    (congrArg (fun d : G.Dart => d.fst) h)
  rw [hs, Nat.mod_eq_of_lt j.isLt] at hp
  exact hp.symm

omit [Fintype V] [DecidableRel G.Adj] in
private theorem touches_implies_dart_touches {x y : G.Dart}
    (h : R.ClassTouches (R.faceDartClass x) (R.faceDartClass y)) : R.FaceTouches x y := by
  obtain ⟨z, h₁, h₂⟩ := h
  exact ⟨z, (R.faceDartClass_eq_iff.1 h₁).symm, (R.faceDartClass_eq_iff.1 h₂).symm⟩

private theorem hex_gap_parity :
    ∀ i j : Fin 6, j.val = (i.val + 1) % 6 ∨ j.val = (i.val + 3) % 6 ∨
      j.val = (i.val + 5) % 6 → i.val % 2 ≠ j.val % 2 := by decide

private theorem hex_sept_neighbor_parity (hR : R.IsPolyhedral) (hCube : ∀ v, G.degree v = 3)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8)
    (hNo16 : ¬ HasCycleLength G 16) (a : R.Face) (hA : R.classFaceLength a = 6) (i j : Fin 6)
    (hB : R.classFaceLength (R.classNeighbor a i.val) = 7)
    (hC : R.classFaceLength (R.classNeighbor a j.val) = 7)
    (hDistinct : R.classNeighbor a i.val ≠ R.classNeighbor a j.val) : i.val % 2 ≠ j.val % 2 := by
  let x := R.faceDart i.val (R.repFaceDart a)
  let y := R.faceDart j.val (R.repFaceDart a)
  have hSX : R.faceDartClass x = a := R.slot_dart_class a i.val
  have hSY : R.faceDartClass y = a := R.slot_dart_class a j.val
  have hS := R.faceDartClass_eq_iff.1 (hSX.trans hSY.symm)
  have hx := (R.classFaceLength_of_class hSX).trans hA
  have hb : R.faceSize x.symm = 7 := hB
  have hc : R.faceSize y.symm = 7 := hC
  have hNe : x ≠ y := by
    intro h
    apply hDistinct
    change R.faceDartClass x.symm = R.faceDartClass y.symm
    rw [h]
  have hAdj := R.class_chain_forces_touch hR hCube hNo16
    (a := a) (by omega) (by omega) (by omega) (R.classNeighbor_touch a i.val)
    (R.classNeighbor_touch a j.val) hDistinct (by omega)
  obtain ⟨k, (rfl | rfl | rfl), hgap⟩ :=
    R.hexagon_two_sept_slot_gap hR hS hx hNe hb hc (R.touches_implies_dart_touches hAdj)
      hNo3 hNo4 hNo8
  · exact hex_gap_parity i j (Or.inl (R.turns_match_positions hR a hA i j 1 hgap))
  · exact hex_gap_parity i j (Or.inr (Or.inl (R.turns_match_positions hR a hA i j 3 hgap)))
  · exact hex_gap_parity i j (Or.inr (Or.inr (R.turns_match_positions hR a hA i j 5 hgap)))

private theorem sept_gap_not_far :
    ∀ i j : Fin 7, i.val = (j.val + 1) % 7 ∨ i.val = (j.val + 2) % 7 ∨
      i.val = (j.val + 5) % 7 ∨ i.val = (j.val + 6) % 7 → j ≠ i + 3 ∧ j ≠ i + 4 := by decide

omit [Fintype V] [DecidableRel G.Adj] in
private theorem sept_hex_neighbor_not_far (hR : R.IsPolyhedral)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8)
    (a : R.Face) (hA : R.classFaceLength a = 7) (i j : Fin 7)
    (hB : R.classFaceLength (R.classNeighbor a i.val) = 7)
    (hC : R.classFaceLength (R.classNeighbor a j.val) = 6)
    (hTouch : R.ClassTouches (R.classNeighbor a j.val) (R.classNeighbor a i.val)) :
    j ≠ i + 3 ∧ j ≠ i + 4 := by
  let x := R.faceDart j.val (R.repFaceDart a)
  let y := R.faceDart i.val (R.repFaceDart a)
  have hSX : R.faceDartClass x = a := R.slot_dart_class a j.val
  have hSY : R.faceDartClass y = a := R.slot_dart_class a i.val
  have hS := R.faceDartClass_eq_iff.1 (hSX.trans hSY.symm)
  have hx := (R.classFaceLength_of_class hSX).trans hA
  have hb : R.faceSize x.symm = 6 := hC
  have hc : R.faceSize y.symm = 7 := hB
  obtain ⟨k, (rfl | rfl | rfl | rfl), hgap⟩ :=
    R.heptagon_hex_sept_slot_gap hR hS hx hb hc (R.touches_implies_dart_touches hTouch) hNo3 hNo4 hNo8
  · exact sept_gap_not_far i j (Or.inl (R.turns_match_positions hR a hA j i 1 hgap))
  · exact sept_gap_not_far i j (Or.inr (Or.inl (R.turns_match_positions hR a hA j i 2 hgap)))
  · exact sept_gap_not_far i j (Or.inr (Or.inr (Or.inl (R.turns_match_positions hR a hA j i 5 hgap))))
  · exact sept_gap_not_far i j (Or.inr (Or.inr (Or.inr (R.turns_match_positions hR a hA j i 6 hgap))))

private theorem hex_fewer_than_three_sept_neighbors (hR : R.IsPolyhedral)
    (hCube : ∀ v, G.degree v = 3) (hNo3 : ¬ HasCycleLength G 3)
    (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8) (hNo16 : ¬ HasCycleLength G 16)
    {a b c d : R.Face} (ha : R.classFaceLength a = 6)
    (hb : R.classFaceLength b = 7) (hc : R.classFaceLength c = 7) (hd : R.classFaceLength d = 7)
    (hab : R.ClassTouches a b) (hac : R.ClassTouches a c) (had : R.ClassTouches a d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  obtain ⟨i, hi⟩ := R.classNeighbor_cover (by omega) hab
  obtain ⟨j, hj⟩ := R.classNeighbor_cover (by omega) hac
  obtain ⟨k, hk⟩ := R.classNeighbor_cover (by omega) had
  let i' := i.cast ha
  let j' := j.cast ha
  let k' := k.cast ha
  have hI : R.classNeighbor a i'.val = b := hi
  have hJ : R.classNeighbor a j'.val = c := hj
  have hK : R.classNeighbor a k'.val = d := hk
  have hB := (congrArg R.classFaceLength hI).trans hb
  have hC := (congrArg R.classFaceLength hJ).trans hc
  have hD := (congrArg R.classFaceLength hK).trans hd
  have hIJ := R.hex_sept_neighbor_parity hR hCube hNo3 hNo4 hNo8 hNo16 a ha i' j' hB hC
    (by rwa [hI, hJ])
  have hIK := R.hex_sept_neighbor_parity hR hCube hNo3 hNo4 hNo8 hNo16 a ha i' k' hB hD
    (by rwa [hI, hK])
  have hJK := R.hex_sept_neighbor_parity hR hCube hNo3 hNo4 hNo8 hNo16 a ha j' k' hC hD
    (by rwa [hJ, hK])
  omega

noncomputable def neutralFaceKind (a : R.Face) : NeutralKind :=
  if R.classFaceLength a = 5 then .pent else if R.classFaceLength a = 6 then .hex else .sept

omit [Fintype V] [DecidableRel G.Adj] in
private theorem neutralFaceKind_pent_iff (a : R.Face) :
    R.neutralFaceKind a = .pent ↔ R.classFaceLength a = 5 := by
  unfold neutralFaceKind
  split_ifs <;> simp_all

omit [Fintype V] [DecidableRel G.Adj] in
private theorem neutralFaceKind_hex_iff (a : R.Face) :
    R.neutralFaceKind a = .hex ↔ R.classFaceLength a = 6 := by
  unfold neutralFaceKind
  split_ifs <;> simp_all

omit [Fintype V] [DecidableRel G.Adj] in
private theorem neutralFaceKind_sept_iff (a : R.Face)
    (h : R.classFaceLength a = 5 ∨ R.classFaceLength a = 6 ∨ R.classFaceLength a = 7) :
    R.neutralFaceKind a = .sept ↔ R.classFaceLength a = 7 := by
  rcases h with h | h | h <;> simp [neutralFaceKind, h]

theorem cubic_neutral_faces_has_short_dyadic (d : G.Dart) (hR : R.IsPolyhedral)
    (hCube : ∀ v, G.degree v = 3) (hNo3 : ¬ HasCycleLength G 3)
    (hSizes : ∀ a, R.classFaceLength a = 5 ∨ R.classFaceLength a = 6 ∨ R.classFaceLength a = 7)
    (hPent : ∀ a, R.classFaceLength a = 5 →
      ∃ b c, b ≠ c ∧ R.classFaceLength b = 7 ∧ R.classFaceLength c = 7 ∧
        R.ClassTouches a b ∧ R.ClassTouches a c)
    (hSept : ∀ a, R.classFaceLength a = 7 → ∃ b, R.classFaceLength b = 5 ∧ R.ClassTouches a b)
    (hPentCap : ∀ a b c d, R.classFaceLength a = 5 →
      R.classFaceLength b = 7 → R.classFaceLength c = 7 → R.classFaceLength d = 7 →
        R.ClassTouches a b → R.ClassTouches a c → R.ClassTouches a d → b ≠ c → b ≠ d → c ≠ d → False) :
    HasShortDyadicCycle G := by
  classical
  by_contra hNo
  have hNo4 : ¬ HasCycleLength G 4 := fun h => hNo (Or.inl h)
  have hNo8 : ¬ HasCycleLength G 8 := fun h => hNo (Or.inr (Or.inl h))
  have hNo16 : ¬ HasCycleLength G 16 := fun h => hNo (Or.inr (Or.inr h))
  have pLen {a : R.Face} := R.neutralFaceKind_pent_iff a
  have hLen {a : R.Face} := R.neutralFaceKind_hex_iff a
  have sLen {a : R.Face} := R.neutralFaceKind_sept_iff a (hSizes a)
  have hFin5 : ∀ i : Fin 5, (i + 1).val = (i.val + 1) % 5 := by decide
  have hFin7 : ∀ i : Fin 7, (i + 1).val = (i.val + 1) % 7 := by decide
  let D : NeutralFans R.Face :=
    { kind := R.neutralFaceKind
      touch := R.ClassTouches
      touch_symm := R.classTouches_symm
      touch_irrefl := fun a => R.classTouches_irrefl hR (by rcases hSizes a with h | h | h <;> omega)
      no_pent_pent := fun ha hb => R.no_two_touching_pentagon_classes hR hNo8 (pLen.1 ha) (pLen.1 hb)
      pent_two_septs := by
        intro a ha
        obtain ⟨b, c, hne, hb, hc, hAb, hAc⟩ := hPent a (pLen.1 ha)
        exact ⟨b, c, hne, sLen.2 hb, sLen.2 hc, hAb, hAc⟩
      sept_some_pent := by
        intro a ha
        obtain ⟨b, hb, h⟩ := hSept a (sLen.1 ha)
        exact ⟨b, pLen.2 hb, h⟩
      pent_not_three_septs := by
        intro a b c e ha hb hc he
        exact hPentCap a b c e (pLen.1 ha) (sLen.1 hb) (sLen.1 hc) (sLen.1 he)
      hex_not_three_septs := by
        intro a b c e ha hb hc he
        exact R.hex_fewer_than_three_sept_neighbors hR hCube hNo3 hNo4 hNo8 hNo16
          (hLen.1 ha) (sLen.1 hb) (sLen.1 hc) (sLen.1 he)
      sept_middle := by
        intro a b c ha hb hc hab hac
        have hA := sLen.1 ha
        have hB := sLen.1 hb
        have hC := hLen.1 hc
        have hNe : b ≠ c := by intro h; subst c; omega
        exact R.classTouches_symm (R.class_chain_forces_touch hR hCube hNo16
          (by omega) (by omega) (by omega) hab hac hNe (by omega))
      hex_middle := by
        intro a b c ha hb hc hca hcb hNe
        have hA := sLen.1 ha
        have hB := sLen.1 hb
        have hC := hLen.1 hc
        exact R.class_chain_forces_touch hR hCube hNo16 (by omega) (by omega) (by omega)
          hca hcb hNe (by omega)
      pent_slot := fun a i => R.classNeighbor a i.val
      pent_slot_touch := fun _ i => R.classNeighbor_touch _ i.val
      pent_slot_cover := by
        intro a b ha hb
        have hP := pLen.1 ha
        obtain ⟨i, hi⟩ := R.classNeighbor_cover (by omega) hb
        exact ⟨i.cast hP, hi⟩
      pent_slot_inj := by
        intro a ha i j h
        have hP := pLen.1 ha
        have hInj := R.classNeighbor_inj (a := a) hR (by omega)
        have he := @hInj (i.cast hP.symm) (j.cast hP.symm) h
        exact Fin.ext (congrArg (fun t : Fin (R.classFaceLength a) => t.val) he)
      pent_slot_next := by
        intro a ha i
        have h : (i + 1).val = (i.val + 1) % R.classFaceLength a := by
          rw [pLen.1 ha]
          exact hFin5 i
        rw [h, R.classNeighbor_mod]
        exact R.classNeighbor_next_touch hCube a i.val
      sept_slot := fun a i => R.classNeighbor a i.val
      sept_slot_touch := fun _ i => R.classNeighbor_touch _ i.val
      sept_slot_cover := by
        intro a b ha hb
        have hS := sLen.1 ha
        obtain ⟨i, hi⟩ := R.classNeighbor_cover (by omega) hb
        exact ⟨i.cast hS, hi⟩
      sept_slot_inj := by
        intro a ha i j h
        have hS := sLen.1 ha
        have hInj := R.classNeighbor_inj (a := a) hR (by omega)
        have he := @hInj (i.cast hS.symm) (j.cast hS.symm) h
        exact Fin.ext (congrArg (fun t : Fin (R.classFaceLength a) => t.val) he)
      sept_slot_next := by
        intro a ha i
        have h : (i + 1).val = (i.val + 1) % R.classFaceLength a := by
          rw [sLen.1 ha]
          exact hFin7 i
        rw [h, R.classNeighbor_mod]
        exact R.classNeighbor_next_touch hCube a i.val
      sept_sept_hex_far := by
        intro a i j ha hi hj hTouch
        exact R.sept_hex_neighbor_not_far hR hNo3 hNo4 hNo8 a (sLen.1 ha) i j
          (sLen.1 hi) (hLen.1 hj) hTouch }
  have hAll : ∀ a, R.classFaceLength a = 6 := fun a => hLen.1 (D.every_neutral_face_is_hex a)
  exact hNo (R.cubic_hexagon_faces_has_short_dyadic d hCube
    (fun e => (R.classFaceLength_of_class (a := R.faceDartClass e) rfl).trans (hAll _)))

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
