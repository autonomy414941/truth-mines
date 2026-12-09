import TruthMines.LebesgueUniversalCovering.PlanarPolygonArea

/-!
# Linear-Time Star-Polygon Area Verifier (`O(N)` List Traversal)

This module wraps `PlanarPolygonArea.volume_polyOfHalfPlanes_lt_of_cert` with a single-pass list
recursion `verifyLoopStar` that avoids repeated `Array` indexing during kernel reduction.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory

def checkLoopEdges (vFirst : ℚ × ℚ) : List (ℚ × ℚ) → List RatHalfPlane → Option ℚ
  | [vLast], [h] =>
    let d := ratDet2 vLast vFirst
    if (0 < d) && (0 < h.rhs) &&
       (h.nx * vLast.1 + h.ny * vLast.2 == h.rhs) &&
       (h.nx * vFirst.1 + h.ny * vFirst.2 == h.rhs) then
      some d
    else none
  | vi :: vj :: vs, h :: hs =>
    let d := ratDet2 vi vj
    if (0 < d) && (0 < h.rhs) &&
       (h.nx * vi.1 + h.ny * vi.2 == h.rhs) &&
       (h.nx * vj.1 + h.ny * vj.2 == h.rhs) then
      match checkLoopEdges vFirst (vj :: vs) hs with
      | none => none
      | some restArea => some (d + restArea)
    else none
  | _, _ => none

def verifyLoopStar (hs : List RatHalfPlane) (verts : List (ℚ × ℚ))
    (ia ib ic : Nat) (wa wb wc areaBound : ℚ) : Bool :=
  match verts, verts[ia]?, verts[ib]?, verts[ic]? with
  | v0 :: _ :: _ :: _, some va, some vb, some vc =>
    (0 < wa) && (0 < wb) && (0 < wc) &&
    (wa * va.1 + wb * vb.1 + wc * vc.1 == 0) &&
    (wa * va.2 + wb * vb.2 + wc * vc.2 == 0) &&
    match checkLoopEdges v0 verts hs with
    | none => false
    | some twoArea => twoArea < 2 * areaBound
  | _, _, _, _ => false

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]; ring

private lemma checkLoopEdges_props (vFirst : ℚ × ℚ) :
    ∀ (vs : List (ℚ × ℚ)) (hs : List RatHalfPlane) (area : ℚ),
      checkLoopEdges vFirst vs hs = some area →
      vs.length = hs.length ∧
      1 ≤ vs.length ∧
      (∀ i < vs.length,
        let vi := vs[i]?.getD (0, 0)
        let vj := if i + 1 < vs.length then vs[i + 1]?.getD (0, 0) else vFirst
        match hs[i]? with
        | none => False
        | some h =>
          0 < ratDet2 vi vj ∧ 0 < h.rhs ∧
          h.nx * vi.1 + h.ny * vi.2 = h.rhs ∧
          h.nx * vj.1 + h.ny * vj.2 = h.rhs) ∧
      area = ((List.range vs.length).map fun i =>
        let vi := vs[i]?.getD (0, 0)
        let vj := if i + 1 < vs.length then vs[i + 1]?.getD (0, 0) else vFirst
        ratDet2 vi vj).sum
  | [], _, _, heq => by simp [checkLoopEdges] at heq
  | [_], [], _, heq => by simp [checkLoopEdges] at heq
  | [_], _ :: _ :: _, _, heq => by simp [checkLoopEdges] at heq
  | [vLast], [h], area, heq => by
    unfold checkLoopEdges at heq
    dsimp only at heq
    split_ifs at heq with hc
    simp only [Option.some.injEq] at heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨hd, hrhs⟩, h1⟩, h2⟩
    refine ⟨rfl, le_rfl, ?_, ?_⟩
    · intro i hi; have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0; simp [hd, hrhs, h1, h2]
    · subst heq; simp
  | _ :: _ :: _, [], _, heq => by simp [checkLoopEdges] at heq
  | vi :: vj :: vtl, h :: htl, area, heq => by
    unfold checkLoopEdges at heq
    dsimp only at heq
    split_ifs at heq with hc
    cases hrec : checkLoopEdges vFirst (vj :: vtl) htl with
    | none => simp [hrec] at heq
    | some restArea =>
      simp only [hrec, Option.some.injEq] at heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨hd, hrhs⟩, h1⟩, h2⟩
      rcases checkLoopEdges_props vFirst (vj :: vtl) htl restArea hrec with ⟨hlen, hge1, hall, hsum⟩
      refine ⟨by simp [hlen], by simp, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp [hd, hrhs, h1, h2]
        | succ k =>
          have hk : k < (vj :: vtl).length := Nat.lt_of_succ_lt_succ hi
          have hsub := hall k hk
          have hlt_iff : (k + 1 + 1 < (vi :: vj :: vtl).length) ↔ (k + 1 < (vj :: vtl).length) := by simp
          simpa [hlt_iff] using hsub
      · subst heq
        rw [hsum, show (vi :: vj :: vtl).length = (vj :: vtl).length + 1 from rfl, List.range_succ_eq_map]
        simp only [List.map_cons, List.sum_cons, List.map_map]
        congr 2
        refine List.map_congr_left fun k _ => ?_
        dsimp only [Function.comp]
        simp

theorem volume_polyOfHalfPlanes_lt_of_loop
    (hs : List RatHalfPlane) (verts : List (ℚ × ℚ))
    (ia ib ic : Nat) (wa wb wc areaBound : ℚ)
    (hok : verifyLoopStar hs verts ia ib ic wa wb wc areaBound = true) :
    volume (polyOfHalfPlanes hs) < ENNReal.ofReal (areaBound : ℝ) := by
  unfold verifyLoopStar at hok
  cases hvs : verts with
  | nil => simp [hvs] at hok
  | cons v0 vt1 =>
    cases vt1 with
    | nil => simp [hvs] at hok
    | cons v1 vt2 =>
      cases vt2 with
      | nil => simp [hvs] at hok
      | cons v2 vrest =>
        rw [hvs] at hok
        cases hia : (v0 :: v1 :: v2 :: vrest)[ia]? with
        | none => simp [hia] at hok
        | some va =>
          cases hib : (v0 :: v1 :: v2 :: vrest)[ib]? with
          | none => simp [hia, hib] at hok
          | some vb =>
            cases hic : (v0 :: v1 :: v2 :: vrest)[ic]? with
            | none => simp [hia, hib, hic] at hok
            | some vc =>
              simp only [hia, hib, hic] at hok
              cases hchk : checkLoopEdges v0 (v0 :: v1 :: v2 :: vrest) hs with
              | none => simp [hchk] at hok
              | some twoArea =>
                simp only [hchk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
                rcases hok with ⟨⟨⟨⟨⟨hwa, hwb⟩, hwc⟩, horig1⟩, horig2⟩, harea⟩
                set vl := v0 :: v1 :: v2 :: vrest
                rcases checkLoopEdges_props v0 vl hs twoArea hchk with ⟨hlen, _, hall, hsum⟩
                let cert : StarPolygonCert := {
                  verts := vl.toArray
                  edgePlaneIdx := (List.range vl.length).toArray
                  ia := ia, ib := ib, ic := ic, wa := wa, wb := wb, wc := wc
                }
                have hia_lt : ia < vl.length := by
                  by_contra hge; rw [Nat.not_lt] at hge
                  rw [List.getElem?_eq_none hge] at hia; simp at hia
                have hib_lt : ib < vl.length := by
                  by_contra hge; rw [Nat.not_lt] at hge
                  rw [List.getElem?_eq_none hge] at hib; simp at hib
                have hic_lt : ic < vl.length := by
                  by_contra hge; rw [Nat.not_lt] at hge
                  rw [List.getElem?_eq_none hge] at hic; simp at hic
                have hmod : ∀ i < vl.length,
                    vl[(i + 1) % vl.length]?.getD (0, 0) =
                    (if i + 1 < vl.length then vl[i + 1]?.getD (0, 0) else v0) := by
                  intro i hi
                  by_cases h1 : i + 1 < vl.length
                  · simp [h1, Nat.mod_eq_of_lt h1]
                  · have heq : i + 1 = vl.length := by omega
                    simp [heq, vl]
                have hstar : verifyStarPolygon hs.toArray cert areaBound = true := by
                  unfold verifyStarPolygon
                  dsimp [cert]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
                  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simp [vl], by simp⟩, by simpa using hia_lt⟩, by simpa using hib_lt⟩,
                    by simpa using hic_lt⟩, hwa⟩, hwb⟩, hwc⟩, ?_, ?_⟩, ?_⟩, ?_⟩
                  · simp only [List.getElem?_toArray, hia, hib, hic, Option.getD_some]; exact horig1
                  · simp only [List.getElem?_toArray, hia, hib, hic, Option.getD_some]; exact horig2
                  · intro i hi_mem
                    simp only [List.size_toArray, List.mem_range] at hi_mem
                    have hi : i < vl.length := hi_mem
                    have hk : (List.range vl.length)[i]?.getD hs.length = i := by
                      rw [List.getElem?_range hi]; rfl
                    have hsub := hall i hi
                    simp only [List.getElem?_toArray, List.size_toArray]
                    rw [hk, hmod i hi]
                    cases hget : hs[i]? with
                    | none => rw [hget] at hsub; exact False.elim hsub
                    | some h =>
                      rw [hget] at hsub
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                      exact ⟨⟨⟨hsub.1, hsub.2.1⟩, hsub.2.2.1⟩, hsub.2.2.2⟩
                  · rw [foldl_add_eq_sum, zero_add]
                    have hsum_eq : (List.map (fun i =>
                        ratDet2 (vl.toArray[i]?.getD (0, 0)) (vl.toArray[(i + 1) % vl.toArray.size]?.getD (0, 0)))
                        (List.range vl.toArray.size)).sum = twoArea := by
                      rw [hsum]
                      simp only [List.size_toArray]
                      congr 1
                      refine List.map_congr_left fun i hi_mem => ?_
                      have hi : i < vl.length := List.mem_range.mp hi_mem
                      simp only [List.getElem?_toArray]
                      rw [hmod i hi]
                    rwa [hsum_eq]
                have hvol := volume_polyOfHalfPlanes_lt_of_cert hs.toArray cert areaBound hstar
                simpa using hvol

end TruthMines.LebesgueUniversalCovering
