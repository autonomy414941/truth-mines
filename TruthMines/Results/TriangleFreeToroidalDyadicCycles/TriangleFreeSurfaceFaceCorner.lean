module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceArcs

/-!
# The three outer arcs of a trivalent face corner

In a proper rotation system distinct adjacent faces can meet only along
the common spoke and its endpoints. Removing the central vertex joins the
three exterior arcs, yielding a 16-cycle for face sizes five, six, eleven.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem faceStep_symm (d : G.Dart) : R.faceStep d.symm = R.next d := by
  change R.next d.symm.symm = _
  rw [SimpleGraph.Dart.symm_symm]

theorem cornerArc_fst (d : G.Dart) : (R.faceDart 2 d.symm).fst = (R.next d).snd := by
  change (R.faceStep (R.faceStep d.symm)).fst = _
  rw [R.faceStep_fst, R.faceStep_symm]

theorem cornerArc_symm_fst (d : G.Dart) : d.symm.fst = d.snd := rfl

noncomputable def cornerArc (d : G.Dart) (hLen : 2 ≤ R.faceSize d.symm) : G.Walk (R.next d).snd d.snd :=
  (R.faceArc d.symm 2 hLen).copy (R.cornerArc_fst d) (cornerArc_symm_fst d)

theorem cornerArc_length (d : G.Dart) (hLen : 2 ≤ R.faceSize d.symm) :
    (R.cornerArc d hLen).length = R.faceSize d.symm - 2 := by
  rw [cornerArc, SimpleGraph.Walk.length_copy, R.faceArc_length]

theorem cornerArc_isPath (hR : R.IsPolyhedral) (d : G.Dart) (hLen : 2 ≤ R.faceSize d.symm) :
    (R.cornerArc d hLen).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [cornerArc, SimpleGraph.Walk.support_copy]
  exact (R.faceArc_isPath hR d.symm 2 hLen (by decide)).support_nodup

theorem cornerArc_mem_face (d : G.Dart) (hLen : 2 ≤ R.faceSize d.symm)
    {x : V} (hx : x ∈ (R.cornerArc d hLen).support) : R.faceHasVertex d.symm x := by
  rw [cornerArc, SimpleGraph.Walk.support_copy] at hx
  exact R.faceArc_mem_face d.symm 2 hLen hx

theorem cornerArc_avoids_center (hR : R.IsPolyhedral) (d : G.Dart) (hLen : 2 ≤ R.faceSize d.symm) :
    d.fst ∉ (R.cornerArc d hLen).support := by
  rw [cornerArc, SimpleGraph.Walk.support_copy]
  have hn := R.faceArc_avoids_skipped hR d.symm 2 1 hLen (by decide) (by decide)
  change (R.faceStep d.symm).fst ∉ _ at hn
  rwa [R.faceStep_fst] at hn

theorem center_mem_cornerFace (d : G.Dart) : R.faceHasVertex d.symm d.fst := by
  refine ⟨R.faceDart 1 d.symm, R.faceDart_sameCycle _ _, ?_⟩
  change (R.faceStep d.symm).fst = _
  rw [R.faceStep_fst]
  rfl

theorem cornerArc_meet_next (hR : R.IsPolyhedral) (d e : G.Dart)
    (hne : ¬ R.faceStep.SameCycle d.symm e.symm) (he : R.next d = e)
    (hD : 2 ≤ R.faceSize d.symm) (hE : 2 ≤ R.faceSize e.symm)
    {x : V} (hxd : x ∈ (R.cornerArc d hD).support) (hxe : x ∈ (R.cornerArc e hE).support) :
    x = e.snd := by
  have ht := R.preservesTail d
  rw [he] at ht
  have ha : d.fst ≠ e.snd := by rw [← ht]; exact e.adj.ne
  have hd (x) (hx : x ∈ (R.cornerArc d hD).support) := R.cornerArc_mem_face d hD hx
  have hu (x) (hx : x ∈ (R.cornerArc e hE).support) := R.cornerArc_mem_face e hE hx
  have hsd : e.snd ∈ (R.cornerArc d hD).support := by
    rw [← he]
    exact SimpleGraph.Walk.start_mem_support _
  have hse : e.snd ∈ (R.cornerArc e hE).support := SimpleGraph.Walk.end_mem_support _
  have hcen := R.center_mem_cornerFace e
  rw [ht] at hcen
  have hx := (hR.2 _ _ hne _ _ ha (R.center_mem_cornerFace d) (hd _ hsd) hcen
    (hu _ hse)).2.2 x (hd _ hxd) (hu _ hxe)
  rcases hx with h | h
  · exact False.elim (R.cornerArc_avoids_center hR d hD (h ▸ hxd))
  · exact h

theorem trivalent_corner_has_C16 (hR : R.IsPolyhedral) (d₀ d₁ d₂ : G.Dart)
    (h₀₁ : R.next d₀ = d₁) (h₁₂ : R.next d₁ = d₂) (h₂₀ : R.next d₂ = d₀)
    (hF₀₁ : ¬ R.faceStep.SameCycle d₀.symm d₁.symm)
    (hF₁₂ : ¬ R.faceStep.SameCycle d₁.symm d₂.symm)
    (hF₂₀ : ¬ R.faceStep.SameCycle d₂.symm d₀.symm)
    (hN₀ : 2 ≤ R.faceSize d₀.symm) (hN₁ : 2 ≤ R.faceSize d₁.symm)
    (hN₂ : 2 ≤ R.faceSize d₂.symm)
    (hN : R.faceSize d₀.symm + R.faceSize d₁.symm + R.faceSize d₂.symm = 22) :
    HasCycleLength G 16 := by
  let p := (R.cornerArc d₀ hN₀).copy (congrArg (fun d : G.Dart => d.snd) h₀₁) rfl
  let q := (R.cornerArc d₂ hN₂).copy (congrArg (fun d : G.Dart => d.snd) h₂₀) rfl
  let r := (R.cornerArc d₁ hN₁).copy (congrArg (fun d : G.Dart => d.snd) h₁₂) rfl
  have hp : p.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by simp only [p, SimpleGraph.Walk.support_copy]; exact (R.cornerArc_isPath hR d₀ hN₀).support_nodup)
  have hq : q.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by simp only [q, SimpleGraph.Walk.support_copy]; exact (R.cornerArc_isPath hR d₂ hN₂).support_nodup)
  have hr : r.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by simp only [r, SimpleGraph.Walk.support_copy]; exact (R.cornerArc_isPath hR d₁ hN₁).support_nodup)
  have hpq : ∀ x ∈ p.support, x ∈ q.support → x = d₀.snd := by
    simp only [p, q, SimpleGraph.Walk.support_copy]
    intro x hp' hq'
    exact R.cornerArc_meet_next hR d₂ d₀ hF₂₀ h₂₀ hN₂ hN₀ hq' hp'
  have hqr : ∀ x ∈ q.support, x ∈ r.support → x = d₂.snd := by
    simp only [q, r, SimpleGraph.Walk.support_copy]
    intro x hq' hr'
    exact R.cornerArc_meet_next hR d₁ d₂ hF₁₂ h₁₂ hN₁ hN₂ hr' hq'
  have hrp : ∀ x ∈ r.support, x ∈ p.support → x = d₁.snd := by
    simp only [r, p, SimpleGraph.Walk.support_copy]
    intro x hr' hp'
    exact R.cornerArc_meet_next hR d₀ d₁ hF₀₁ h₀₁ hN₀ hN₁ hp' hr'
  have hSum : p.length + q.length + r.length = 16 := by
    simp only [p, q, r, SimpleGraph.Walk.length_copy, R.cornerArc_length]
    omega
  obtain ⟨w, hw, hwLen⟩ := three_arc_boundary p q r hp hq hr hpq hqr hrp (by omega)
  exact ⟨d₁.snd, w, hw, hwLen.trans hSum⟩

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
