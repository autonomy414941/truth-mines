module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHubDiagram

/-!
# The two actual exterior hexagons at a neutral four-face hub

At either pentagonal end of the rim, the cubic radial endpoint has an
exterior hexagon. Its two incident rim edges specify the four-edge
external path. Proper intersection restricts its interior contacts to
the remote part of the rim, giving the forced-octagon argument.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

private theorem hub_block_at_least_three : ∀ i : Fin 4, 3 ≤ hubRimBlockLength i := by decide

def hubBefore (i : Fin 4) : Fin 15 :=
  hubRimLabel (i + 3) ⟨hubRimBlockLength (i + 3) - 1, by
    have := hub_block_at_least_three (i + 3)
    omega⟩

def hubAfter (i : Fin 4) : Fin 15 :=
  hubRimLabel i ⟨1, by have := hub_block_at_least_three i; omega⟩

def HubAllowedAt (i : Fin 4) (u : Fin 15) : Prop :=
  HubSites (if i = 0 then u else hubHalfTurn u)

private theorem hub_sites_cover :
    ∀ (i : Fin 4), i = 0 ∨ i = 2 → ∀ u : Fin 15, u = 14 ∨
      (∃ k, hubRimLabel i k = u) ∨ (∃ k, hubRimLabel (i + 3) k = u) ∨
      u = hubRimLabel (i + 1) ⟨0, by have := hub_block_at_least_three (i + 1); omega⟩ ∨
      HubAllowedAt i u := by
  simp only [HubAllowedAt, HubSites]
  decide

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [Fintype R.Face]

theorem alternating_hub_exterior_walk (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3) (hNo : ¬ HasShortDyadicCycle G)
    (hZero : ∀ a, R.finalCharge a = 0) (d : G.Dart) (hp : R.FourDartPeriod d)
    (hSizes : ∀ j, R.faceSize (R.fourDart d j).symm = hubFaceSize j)
    (hCubic : ∀ j, G.degree (R.fourDart d j).snd = 3)
    (P : ∀ j, R.HubPanel d j) (i : Fin 4) (hi : i = 0 ∨ i = 2) :
    ∃ p : G.Walk (R.hubChart d P (hubBefore i)) (R.hubChart d P (hubAfter i)),
      p.IsPath ∧ p.length = 4 ∧ HasAllowedContacts (R.hubChart d P) p (HubAllowedAt i) := by
  classical
  let f := R.hubChart d P
  let a := R.fourDart d i
  let t := a.symm
  let b := R.fourDart d (i + 3)
  let u := R.faceDart (R.faceSize t - 1) t
  let q := u.symm
  let r := R.next t
  let e := r.symm
  have hl₀ : ∀ j : Fin 4, hubFaceSize j - 2 = hubRimBlockLength j := by decide
  have hL (j : Fin 4) : (P j).outer.length = hubRimBlockLength j :=
    (P j).length_eq.trans ((congrArg (fun n : ℕ => n - 2) (hSizes j)).trans (hl₀ j))
  have hiP : R.faceSize t = 5 := by
    change R.faceSize (R.fourDart d i).symm = 5
    rw [hSizes i]
    rcases hi with rfl | rfl <;> decide
  have hU : R.faceStep u = t := by
    change R.faceDart 1 (R.faceDart (R.faceSize t - 1) t) = t
    rw [R.faceDart_add, Nat.sub_add_cancel (by omega : 1 ≤ R.faceSize t), R.faceDart_close]
  have hNextQ : R.next q = t := hU
  have hMinP : Function.minimalPeriod (⇑R.next) t = 3 := (R.next_period_eq_degree t).trans (hCubic i)
  have hNextR : R.next r = q := by
    apply R.next.injective
    have h := Function.isPeriodicPt_minimalPeriod (⇑R.next) t
    rw [hMinP] at h
    exact h.trans hNextQ.symm
  have hE : R.faceStep e = q := hNextR
  have hEq : R.faceStep.SameCycle e q := hE ▸ R.faceDart_sameCycle 1 e
  have hPrev : R.faceStep b.symm = a := by
    have h := R.fourDart_step hp (i + 3)
    change R.next b = R.fourDart d ((i + 3) + 1) at h
    have hCon : (i + 3) + 1 = i := (by decide : ∀ i : Fin 4, (i + 3) + 1 = i) i
    rw [hCon] at h
    exact h
  have hPrev2 : R.faceDart 2 b.symm = r := by
    change R.faceStep (R.faceStep b.symm) = r
    rw [hPrev]
    rfl
  have hPrevR : R.faceStep.SameCycle b.symm r := hPrev2 ▸ R.faceDart_sameCycle 2 b.symm
  have hTu : R.faceStep.SameCycle t u := R.faceDart_sameCycle _ t
  have hDeg : G.degree d.fst = 4 := (R.next_period_eq_degree d).symm.trans hp
  have hiDirty : R.IsDirtyPentagon (R.hubFace d i) := by
    refine ⟨hiP, ?_⟩
    intro h
    have hC := (R.classCubic_iff_isCubicFace rfl).1 h
    have hV := (R.classHasVertex_iff rfl _).1 (R.hubFace_has_center hp i)
    have h3 := (R.isCubicFace_iff_degrees t).1 hC d.fst hV
    omega
  have hTouch : R.ClassTouches (R.hubFace d i) (R.faceDartClass e) :=
    ⟨u, R.faceDartClass_eq_iff.2 hTu.symm, R.faceDartClass_eq_iff.2 hEq.symm⟩
  have hE6 : R.faceSize e = 6 := by
    have hSize := R.neutral_mixed_face_sizes hR hMin hNo3 hNo hZero (R.faceDartClass e)
    rcases hSize with h5 | h6 | h7
    · exact False.elim (R.no_two_touching_pentagon_classes hR (fun h => hNo (Or.inr (Or.inl h))) hiDirty.1 h5 hTouch)
    · exact h6
    · exact False.elim (R.neutral_heptagon_avoids_dirty_pentagon hR hMin hNo3 hNo _
        h7 (hZero (Sum.inr _)) _ hiDirty hTouch)
  have hET : R.faceStep.SameCycle t q.symm := by
    change R.faceStep.SameCycle t u.symm.symm
    simpa only [SimpleGraph.Dart.symm_symm] using hTu
  have hDiffR : ¬ R.faceStep.SameCycle e t := by
    intro h
    apply R.face_step_other_side_distinct hR q (by rw [← R.faceSize_sameCycle hEq, hE6]; decide)
    exact hEq.symm.trans (h.trans hET)
  have hDiffL : ¬ R.faceStep.SameCycle e b.symm := by
    intro h
    apply R.face_step_other_side_distinct hR e (by omega)
    simpa only [e, SimpleGraph.Dart.symm_symm] using h.trans hPrevR
  have hAfter : f (hubAfter i) = q.snd := by
    change R.hubChart d P (hubRimLabel i ⟨1, by have := hub_block_at_least_three i; omega⟩) = q.snd
    rw [R.hubChart_rim, (P i).getVert_eq (show 1 ≤ (P i).outer.length by have := hL i; have := hub_block_at_least_three i; omega)]
    have hIdx : 2 + ((P i).outer.length - 1) = R.faceSize t - 1 := by
      have hh : (P i).outer.length = R.faceSize t - 2 := (P i).length_eq
      omega
    rw [hIdx]
    rfl
  have hBefore : f (hubBefore i) = r.snd := by
    change R.hubChart d P (hubRimLabel (i + 3) ⟨hubRimBlockLength (i + 3) - 1, by
      have := hub_block_at_least_three (i + 3); omega⟩) = r.snd
    rw [R.hubChart_rim, (P (i + 3)).getVert_eq (show hubRimBlockLength (i + 3) - 1 ≤
      (P (i + 3)).outer.length by rw [hL]; omega)]
    have hIdx : 2 + ((P (i + 3)).outer.length - (hubRimBlockLength (i + 3) - 1)) = 3 := by
      rw [hL]
      have := hub_block_at_least_three (i + 3)
      omega
    rw [hIdx]
    exact (R.faceDart_one_fst (R.faceDart 2 b.symm)).trans
      (congrArg (fun a : G.Dart => a.snd) hPrev2)
  let Q := R.faceInterval e 2 4
  have hQA : (R.faceDart 2 e).fst = f (hubAfter i) := by
    change (R.faceStep (R.faceStep e)).fst = f (hubAfter i)
    rw [hE, R.faceStep_fst, hAfter]
  have hQB : (R.faceDart (2 + 4) e).fst = f (hubBefore i) := by
    rw [show 2 + 4 = R.faceSize e by omega, R.faceDart_close, hBefore]
    rfl
  let w := Q.copy hQA hQB
  let p := w.reverse
  have hW : w.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa only [w, Q, SimpleGraph.Walk.support_copy] using
      (R.faceInterval_isPath hR e 2 4 (by omega)).support_nodup)
  have hP : p.IsPath := hW.reverse
  have hL' : p.length = 4 := by
    simp only [p, w, Q, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, R.faceInterval_length]
  refine ⟨p, hP, hL', ?_⟩
  intro k hk hkp j hJ
  have hV : p.getVert k ∈ Q.support := by
    simpa only [p, w, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_copy, List.mem_reverse] using
      p.getVert_mem_support k
  have hEpoint : R.faceHasVertex e (p.getVert k) := R.faceInterval_mem_face e 2 4 hV
  have hTail : q.fst = e.snd := (congrArg (fun a : G.Dart => a.fst) hE).symm.trans (R.faceStep_fst e)
  have hN₁ : p.getVert k ≠ e.snd := by
    intro h
    have hV' := hV
    dsimp only [Q] at hV'
    rw [R.faceInterval_support, List.mem_ofFn] at hV'
    obtain ⟨l, hl⟩ := hV'
    have hOne := R.faceDart_one_fst e
    have he := R.faceIndex_mod_eq_of_vertex_eq hR e (show 0 < R.faceSize e by omega)
      ((hl.trans h).trans hOne.symm)
    rw [hE6] at he
    have hFin := l.isLt
    by_cases hL : 2 + l.val < 6
    · rw [Nat.mod_eq_of_lt hL] at he
      omega
    · have heq : 2 + l.val = 6 := by omega
      rw [heq, Nat.mod_self] at he
      omega
  have hN₀ : p.getVert k ≠ e.fst := by
    intro h
    have hS : e.fst = p.getVert 0 := hBefore.symm.trans p.getVert_zero.symm
    have he := hP.getVert_injOn hkp.le (Nat.zero_le _) (h.trans hS)
    omega
  have hN₂ : p.getVert k ≠ q.snd := by
    intro h
    have hS : q.snd = p.getVert p.length := hAfter.symm.trans p.getVert_length.symm
    have hh : p.length ∈ {j | j ≤ p.length} := Nat.le_refl _
    have he := hP.getVert_injOn hkp.le hh (h.trans hS)
    omega
  have hOutsideRight : ¬ R.faceHasVertex t (p.getVert k) := by
    intro h
    rcases R.face_meet_only_at_spoke q hR hDiffR hEq hET hEpoint h with h₁ | h₂
    · exact hN₁ (h₁.trans hTail)
    · exact hN₂ h₂
  have hOutsideLeft : ¬ R.faceHasVertex b.symm (p.getVert k) := by
    intro h
    have hOR : R.faceStep.SameCycle b.symm e.symm := by
      simpa only [e, SimpleGraph.Dart.symm_symm] using hPrevR
    rcases R.face_meet_only_at_spoke e hR hDiffL (Equiv.Perm.SameCycle.refl _ _) hOR hEpoint h with h₁ | h₂
    · exact hN₀ h₁
    · exact hN₁ h₂
  rcases hub_sites_cover i hi j with rfl | ⟨k', rfl⟩ | ⟨k', rfl⟩ | rfl | h
  · change p.getVert k = R.hubChart d P 14 at hJ
    rw [R.hubChart_center] at hJ
    exact False.elim (hOutsideRight (hJ.symm ▸ (R.classHasVertex_iff rfl _).1 (R.hubFace_has_center hp i)))
  · change p.getVert k = R.hubChart d P (hubRimLabel i k') at hJ
    rw [R.hubChart_rim] at hJ
    exact False.elim (hOutsideRight ((P i).mem_face (hJ.symm ▸ (P i).outer.getVert_mem_support k'.val)))
  · change p.getVert k = R.hubChart d P (hubRimLabel (i + 3) k') at hJ
    rw [R.hubChart_rim] at hJ
    exact False.elim (hOutsideLeft ((P (i + 3)).mem_face (hJ.symm ▸ (P (i + 3)).outer.getVert_mem_support k'.val)))
  · change p.getVert k = R.hubChart d P (hubRimLabel (i + 1) _) at hJ
    rw [R.hubChart_rim, SimpleGraph.Walk.getVert_zero] at hJ
    exact False.elim (hOutsideRight ((P i).mem_face (hJ.symm ▸ (P i).outer.end_mem_support)))
  · exact h

theorem neutral_alternating_hub_has_dyadic (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3)
    (hZero : ∀ a, R.finalCharge a = 0) (d : G.Dart) (hp : R.FourDartPeriod d)
    (hSizes : ∀ j, R.faceSize (R.fourDart d j).symm = hubFaceSize j)
    (hCubic : ∀ j, G.degree (R.fourDart d j).snd = 3) : HasShortDyadicCycle G := by
  by_contra hNo
  let P := fun i => R.hubPanel hR d hp i (by rw [hSizes]; exact (by decide : ∀ j : Fin 4, 3 ≤ hubFaceSize j) i)
  let f := R.hubChart d P
  have hM : ∀ i : Fin 4, hubFaceSize i - 2 = hubRimBlockLength i := by decide
  have hLen (i : Fin 4) : (P i).outer.length = hubRimBlockLength i := by rw [(P i).length_eq, hSizes, hM]
  obtain ⟨p, hP, hl, hS⟩ := R.alternating_hub_exterior_walk hR hMin hNo3 hNo hZero d hp hSizes hCubic P 0 (Or.inl rfl)
  obtain ⟨q, hQ, hm, hT⟩ := R.alternating_hub_exterior_walk hR hMin hNo3 hNo hZero d hp hSizes hCubic P 2 (Or.inr rfl)
  have hS' : HasAllowedContacts f p HubSites := by
    intro k hk hkp u he
    simpa [HubAllowedAt] using hS k hk hkp u he
  have hT' : HasAllowedContacts (f ∘ hubHalfTurn) q HubSites := by
    intro k hk hkq u he
    have hh := hT k hk hkq (hubHalfTurn u) he
    simpa only [HubAllowedAt, (by decide : (2 : Fin 4) ≠ 0), ite_false, hubHalfTurn_involution u] using hh
  exact hNo (four_face_hub_two_exteriors_has_dyadic f (R.hubChart_injective hR d hp P hLen)
    (R.hubChart_edges d P hLen) p hP hl hS' q hQ hm hT')

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
