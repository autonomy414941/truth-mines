module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHubAlternation
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceHubExterior

/-!
# The actual fourteen-edge rim of a four-face hub

The four face intervals leave out the central vertex. Proper
intersection makes adjacent panels meet only at a shared radial
neighbor, and opposite panels have disjoint outer intervals.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

structure HubPanel (R : CyclicNeighbors G) (d : G.Dart) (i : Fin 4) where
  outer : G.Walk (R.fourDart d i).snd (R.fourDart d (i + 1)).snd
  isPath : outer.IsPath
  length_eq : outer.length = R.faceSize (R.fourDart d i).symm - 2
  mem_face {v : V} : v ∈ outer.support → R.faceHasVertex (R.fourDart d i).symm v
  avoids_center : d.fst ∉ outer.support
  getVert_eq {k : ℕ} (hk : k ≤ outer.length) :
    outer.getVert k = (R.faceDart (2 + (outer.length - k)) (R.fourDart d i).symm).fst

noncomputable def hubPanel (hR : R.IsPolyhedral) (d : G.Dart) (hp : R.FourDartPeriod d)
    (i : Fin 4) (hMin : 3 ≤ R.faceSize (R.fourDart d i).symm) : R.HubPanel d i := by
  let a := R.fourDart d i
  let b := R.fourDart d (i + 1)
  let e := a.symm
  let n := R.faceSize e
  have hn : 3 ≤ n := hMin
  let q := R.faceInterval e 2 (n - 2)
  have hStep : R.faceStep e = b := R.fourDart_step hp i
  have hStart : (R.faceDart 2 e).fst = b.snd := by
    change (R.faceStep (R.faceStep e)).fst = b.snd
    rw [hStep, R.faceStep_fst]
  have hEnd : (R.faceDart (2 + (n - 2)) e).fst = a.snd := by
    rw [show 2 + (n - 2) = R.faceSize e by omega, R.faceDart_close]
    rfl
  let w := q.copy hStart hEnd
  let p := w.reverse
  have hLen : p.length = n - 2 := by
    simp only [p, w, q, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, R.faceInterval_length]
  have hSupp {v : V} (hv : v ∈ p.support) : v ∈ q.support := by
    simpa only [p, w, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_copy, List.mem_reverse] using hv
  have hPathW : w.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    simpa only [w, q, SimpleGraph.Walk.support_copy] using
      (R.faceInterval_isPath hR e 2 (n - 2) (by omega)).support_nodup)
  refine ⟨p, hPathW.reverse, hLen, fun hv => R.faceInterval_mem_face e 2 (n - 2) (hSupp hv), ?_, ?_⟩
  · intro h
    have hQ := hSupp h
    dsimp only [q] at hQ
    rw [R.faceInterval_support, List.mem_ofFn] at hQ
    obtain ⟨j, hj⟩ := hQ
    have hIndex := j.isLt
    have hOne : (R.faceDart 1 e).fst = d.fst := (R.faceDart_one_fst e).trans (R.fourDart_sameTail d i)
    have he := R.faceIndex_mod_eq_of_vertex_eq hR e (show 0 < n by omega) (hj.trans hOne.symm)
    change (2 + j.val) % n = 1 % n at he
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at he
    by_cases hLT : 2 + j.val < n
    · rw [Nat.mod_eq_of_lt hLT] at he
      omega
    · have heq : 2 + j.val = n := by omega
      rw [heq, Nat.mod_self] at he
      omega
  · intro k hk
    have hK : p.length - k ≤ w.length := by
      rw [show w.length = n - 2 by simp only [w, q, SimpleGraph.Walk.length_copy, R.faceInterval_length]]
      omega
    change w.reverse.getVert k = _
    rw [SimpleGraph.Walk.getVert_reverse]
    have hw : w.length = p.length := (SimpleGraph.Walk.length_reverse _).symm
    rw [hw, w.getVert_eq_support_getElem hK]
    simp only [w, q, SimpleGraph.Walk.support_copy, R.faceInterval_support, List.getElem_ofFn]
    rfl

theorem fourDart_snd_inj {d : G.Dart} (hp : R.FourDartPeriod d) :
    Function.Injective (fun i => (R.fourDart d i).snd) := by
  intro i j h
  apply R.fourDart_injective hp
  apply SimpleGraph.Dart.ext
  exact Prod.ext ((R.fourDart_sameTail d i).trans (R.fourDart_sameTail d j).symm) h

theorem hub_panel_edge_at_center (hR : R.IsPolyhedral) {d : G.Dart} (hp : R.FourDartPeriod d)
    {i : Fin 4} {x : V} (h : R.faceHasEdge (R.fourDart d i).symm d.fst x) :
    x = (R.fourDart d i).snd ∨ x = (R.fourDart d (i + 1)).snd := by
  let e := (R.fourDart d i).symm
  let b := R.fourDart d (i + 1)
  have hb : R.faceStep e = b := R.fourDart_step hp i
  have hTail : b.fst = d.fst := R.fourDart_sameTail d (i + 1)
  have hS : R.faceStep.SameCycle e b := by
    have hh := R.faceDart_sameCycle 1 e
    change R.faceStep.SameCycle e (R.faceStep e) at hh
    rwa [hb] at hh
  obtain ⟨a, ha, hA | hA⟩ := h
  · have he := hR.1 a b (ha.symm.trans hS) (hA.1.trans hTail.symm)
    exact Or.inr (hA.2.symm.trans (congrArg (fun a : G.Dart => a.snd) he))
  · have hS' : R.faceStep.SameCycle e (R.faceStep a) := ha.trans (R.faceDart_sameCycle 1 a)
    have he := hR.1 (R.faceStep a) b (hS'.symm.trans hS)
      ((R.faceStep_fst a).trans (hA.2.trans hTail.symm))
    have he' := R.faceStep.injective (he.trans hb.symm)
    exact Or.inl (hA.1.symm.trans (congrArg (fun a : G.Dart => a.fst) he'))

theorem hub_adjacent_outers_intersection (hR : R.IsPolyhedral) {d : G.Dart} (hp : R.FourDartPeriod d)
    (P : ∀ i, R.HubPanel d i) (i : Fin 4) {v : V}
    (hA : v ∈ (P i).outer.support) (hB : v ∈ (P (i + 1)).outer.support) :
    v = (R.fourDart d (i + 1)).snd := by
  have hDiff : ¬ R.faceStep.SameCycle (R.fourDart d i).symm (R.fourDart d (i + 1)).symm :=
    fun h => (by decide : ∀ i : Fin 4, i ≠ i + 1) i
      (R.hubFace_inj hR hp (R.faceDartClass_eq_iff.2 h))
  have hShared := R.faceDartClass_eq_iff.1 (R.hubFace_outgoing_class hp i).symm
  have hMeet := R.face_meet_only_at_spoke (R.fourDart d (i + 1)) hR hDiff hShared
    (Equiv.Perm.SameCycle.refl _ _) ((P i).mem_face hA) ((P (i + 1)).mem_face hB)
  rcases hMeet with h | h
  · exact False.elim ((P i).avoids_center ((h.trans (R.fourDart_sameTail d (i + 1))) ▸ hA))
  · exact h

theorem hub_opposite_outers_disjoint (hR : R.IsPolyhedral) {d : G.Dart} (hp : R.FourDartPeriod d)
    (P : ∀ i, R.HubPanel d i) (i : Fin 4) {v : V}
    (hA : v ∈ (P i).outer.support) (hB : v ∈ (P (i + 2)).outer.support) : False := by
  have hDiff : ¬ R.faceStep.SameCycle (R.fourDart d i).symm (R.fourDart d (i + 2)).symm :=
    fun h => (by decide : ∀ i : Fin 4, i ≠ i + 2) i
      (R.hubFace_inj hR hp (R.faceDartClass_eq_iff.2 h))
  have hNe : d.fst ≠ v := fun h => (P i).avoids_center (h.symm ▸ hA)
  have hCenter (j : Fin 4) : R.faceHasVertex (R.fourDart d j).symm d.fst :=
    (R.classHasVertex_iff rfl _).1 (R.hubFace_has_center hp j)
  obtain ⟨h₁, h₂, _⟩ := hR.2 _ _ hDiff _ _ hNe (hCenter i) ((P i).mem_face hA)
    (hCenter (i + 2)) ((P (i + 2)).mem_face hB)
  have noSlot := (by decide : ∀ i : Fin 4, i ≠ i + 2 ∧ i ≠ (i + 2) + 1 ∧
    i + 1 ≠ i + 2 ∧ i + 1 ≠ (i + 2) + 1) i
  rcases R.hub_panel_edge_at_center hR hp h₁ with ha | ha <;>
    rcases R.hub_panel_edge_at_center hR hp h₂ with hb | hb
  · exact noSlot.1 (R.fourDart_snd_inj hp (ha.symm.trans hb))
  · exact noSlot.2.1 (R.fourDart_snd_inj hp (ha.symm.trans hb))
  · exact noSlot.2.2.1 (R.fourDart_snd_inj hp (ha.symm.trans hb))
  · exact noSlot.2.2.2 (R.fourDart_snd_inj hp (ha.symm.trans hb))

def hubRimBlockLength : Fin 4 → ℕ := ![3, 4, 3, 4]
def hubRimOffset : Fin 4 → ℕ := ![0, 3, 7, 10]

private theorem hubRim_block_bound : ∀ i : Fin 4, hubRimOffset i + hubRimBlockLength i ≤ 14 := by decide
private theorem hubRim_block_positive : ∀ i : Fin 4, 0 < hubRimBlockLength i := by decide

def hubRimLabel (i : Fin 4) (k : Fin (hubRimBlockLength i)) : Fin 15 :=
  ⟨hubRimOffset i + k.val, by have := k.isLt; have := hubRim_block_bound i; omega⟩

def hubRimBlock (u : Fin 15) : Fin 4 :=
  if u.val < 3 then 0 else if u.val < 7 then 1 else if u.val < 10 then 2 else 3

def hubChart (d : G.Dart) (P : ∀ i, R.HubPanel d i) (u : Fin 15) : V :=
  if u = 14 then d.fst
  else (P (hubRimBlock u)).outer.getVert (u.val - hubRimOffset (hubRimBlock u))

private theorem hubRim_label_decodes : ∀ (i : Fin 4) (k : Fin (hubRimBlockLength i)),
    hubRimLabel i k ≠ 14 ∧ hubRimBlock (hubRimLabel i k) = i ∧
      (hubRimLabel i k).val - hubRimOffset i = k.val := by decide

theorem hubChart_rim (d : G.Dart) (P : ∀ i, R.HubPanel d i)
    (i : Fin 4) (k : Fin (hubRimBlockLength i)) :
    R.hubChart d P (hubRimLabel i k) = (P i).outer.getVert k.val := by
  have h := hubRim_label_decodes i k
  unfold hubChart
  simp only [h.1, ite_false]
  have hk : (hubRimLabel i k).val - hubRimOffset (hubRimBlock (hubRimLabel i k)) = k.val := by
    rw [h.2.1, h.2.2]
  rw [hk]
  exact congrArg (fun j : Fin 4 => (P j).outer.getVert k.val) h.2.1

theorem hubChart_center (d : G.Dart) (P : ∀ i, R.HubPanel d i) : R.hubChart d P 14 = d.fst := by
  simp [hubChart]

private theorem hubRim_label_cover : ∀ u : Fin 15, u = 14 ∨ ∃ (i : Fin 4) (k : Fin (hubRimBlockLength i)),
    hubRimLabel i k = u := by decide

private theorem hubRim_neighbors_cover : ∀ u v : Fin 15, hubRimForward u v = true →
    (u = 14 ∧ ∃ i, v = hubRimLabel i ⟨0, hubRim_block_positive i⟩) ∨
    ∃ (i : Fin 4) (k : Fin (hubRimBlockLength i)), u = hubRimLabel i k ∧
      ((∃ l : Fin (hubRimBlockLength i), l.val = k.val + 1 ∧ v = hubRimLabel i l) ∨
        (k.val + 1 = hubRimBlockLength i ∧ v = hubRimLabel (i + 1) ⟨0, hubRim_block_positive (i + 1)⟩)) := by decide

theorem hubChart_edges (d : G.Dart) (P : ∀ i, R.HubPanel d i)
    (hLen : ∀ i, (P i).outer.length = hubRimBlockLength i)
    (u v : Fin 15) (h : hubRimEdge u v = true) : G.Adj (R.hubChart d P u) (R.hubChart d P v) := by
  have hF (u v : Fin 15) (hF : hubRimForward u v = true) : G.Adj (R.hubChart d P u) (R.hubChart d P v) := by
    rcases hubRim_neighbors_cover u v hF with ⟨rfl, i, rfl⟩ | ⟨i, k, rfl, he⟩
    · rw [R.hubChart_center, R.hubChart_rim, SimpleGraph.Walk.getVert_zero, ← R.fourDart_sameTail d i]
      exact (R.fourDart d i).adj
    · have hk : k.val < (P i).outer.length := (hLen i).symm ▸ k.isLt
      have ha := (P i).outer.adj_getVert_succ hk
      rcases he with ⟨l, hl, rfl⟩ | ⟨hl, rfl⟩
      · rw [R.hubChart_rim, R.hubChart_rim, hl]
        exact ha
      · have he : k.val + 1 = (P i).outer.length := hl.trans (hLen i).symm
        rw [he, SimpleGraph.Walk.getVert_length] at ha
        rw [R.hubChart_rim, R.hubChart_rim, SimpleGraph.Walk.getVert_zero]
        exact ha
  rw [hubRimEdge, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hF u v h
  · exact (hF v u h).symm

theorem hubChart_injective (hR : R.IsPolyhedral) (d : G.Dart) (hp : R.FourDartPeriod d)
    (P : ∀ i, R.HubPanel d i) (hLen : ∀ i, (P i).outer.length = hubRimBlockLength i) :
    Function.Injective (R.hubChart d P) := by
  intro u v h
  rcases hubRim_label_cover u with rfl | ⟨i, a, rfl⟩ <;>
    rcases hubRim_label_cover v with rfl | ⟨j, b, rfl⟩
  · rfl
  · rw [R.hubChart_center, R.hubChart_rim] at h
    exact False.elim ((P j).avoids_center (h.symm ▸ (P j).outer.getVert_mem_support b.val))
  · rw [R.hubChart_center, R.hubChart_rim] at h
    exact False.elim ((P i).avoids_center (h ▸ (P i).outer.getVert_mem_support a.val))
  · rw [R.hubChart_rim, R.hubChart_rim] at h
    have ha := (P i).outer.getVert_mem_support a.val
    have hb := (P j).outer.getVert_mem_support b.val
    have hAi : a.val < (P i).outer.length := (hLen i).symm ▸ a.isLt
    have hBi : b.val < (P j).outer.length := (hLen j).symm ▸ b.isLt
    have hCase := (by decide : ∀ i j : Fin 4, i = j ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 2) i j
    rcases hCase with rfl | rfl | rfl | rfl
    · exact congrArg (hubRimLabel i) (Fin.ext ((P i).isPath.getVert_injOn hAi.le hBi.le h))
    · have hV := R.hub_adjacent_outers_intersection hR hp P i ha (h.symm ▸ hb)
      have hEq := (P i).isPath.getVert_injOn hAi.le
        (show (P i).outer.length ∈ {n | n ≤ (P i).outer.length} from Nat.le_refl _)
        (hV.trans (P i).outer.getVert_length.symm)
      omega
    · have hV := R.hub_adjacent_outers_intersection hR hp P j hb (h ▸ ha)
      have hEq := (P j).isPath.getVert_injOn hBi.le
        (show (P j).outer.length ∈ {n | n ≤ (P j).outer.length} from Nat.le_refl _)
        (hV.trans (P j).outer.getVert_length.symm)
      omega
    · exact False.elim (R.hub_opposite_outers_disjoint hR hp P i ha (h.symm ▸ hb))

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
