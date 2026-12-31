module

public import TruthMines.Results.SetAgreement.Space.Faces
public import TruthMines.Core.Distributed.ExecutionCells.Edges

/-!
# Opening a fixed coordinate into an edge

This operation applies to both an inspection and a blind write.
When the new write has higher priority than the old active writes,
the operation commutes with all old cuts.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {p i : P} {s t : S} {T : Finset P} {v : Option (Post A V S)}

namespace Scene

def LiveEdge (W : Scene P A V S) (M : Protocol P A V S D) (x : Disk P A V S)
    (p : P) (s t : S) (v : Option (Post A V S)) : Prop :=
  (v = none ∧ ∃ r, M.next s = .inspect r ∧ t = r x.mem) ∨
    ∃ u, v = some u ∧ u.src = s ∧ u.dst = t ∧ M.next s = .write u.slot u.val t ∧
      W.Allow p u.slot ∧ W.Rank p u ∧
      ∀ j ∈ W.team, ∀ w, x.act j = some w → w.slot = u.slot → w.rank < u.rank

omit [DecidableEq P] [DecidableEq A] in
theorem LiveEdge.lower (hv : W.LiveEdge M x p s t v) (ht : s ≠ t) : Post.fire t v = none := by
  rcases hv with ⟨rfl,_⟩ | ⟨u,rfl,hu,_⟩
  · rfl
  simp [Post.fire,hu,Ne.symm ht]

omit [DecidableEq P] in
theorem LiveEdge.higher (hv : W.LiveEdge M x p s t v) {a : Disk.Place P S}
    (ha : a ∈ x.cuts W.team) : Post.trim (x.hit a) v = v := by
  rcases hv with ⟨rfl,_⟩ | ⟨u,rfl,_,_,_,_,_,hu⟩
  · simp
  refine Post.trim_some.mpr ⟨rfl,fun w hw he => ?_⟩
  have hd := hu _ (Disk.mem_cuts.mp ha).1 _ (Post.fire_some.mp hw).1 he.1.symm
  exact (not_lt.mpr hd.le) he.2

theorem Fit.edge (g : W.Good M) (h : W.Fit M x) (hp : p ∈ W.team) (hs : x.box p = {s})
    (ht : s ≠ t) (hv : W.LiveEdge M x p s t v) : W.Fit M (x.edge p s t v) := by
  refine ⟨fun j hj => (x.edge_away (show j ≠ p from fun e => hj (e.symm ▸ hp)) s t v).trans
    (h.outside _ hj),?_,?_,?_,?_⟩
  · intro j hj
    by_cases he : j = p
    · subst j; simp
    rw [(x.edge_away he s t v).1]
    exact h.full _ hj
  · intro j hj w hw
    by_cases he : j = p
    · subst j
      rw [Disk.edge_act] at hw
      rcases hv with ⟨hf,_⟩ | ⟨u,hu,ha,hb,hc,hd,hr,_⟩
      · rw [hf] at hw; contradiction
      rw [hw] at hu
      cases hu
      subst s t
      exact ⟨hc,ht,Disk.edge_box ..,hd,hr⟩
    rw [(x.edge_away he s t v).2] at hw
    unfold Valid
    rw [(x.edge_away he s t v).1]
    exact h.valid j hj w hw
  · intro j hj k hk he w u hw hu eq
    by_cases ej : j = p
    · subst j
      rw [Disk.edge_act] at hw
      rw [(x.edge_away (Ne.symm he) s t v).2] at hu
      rcases hv with ⟨hf,_⟩ | ⟨z,hz,_,_,_,_,_,hr⟩
      · rw [hf] at hw; contradiction
      rw [hw] at hz
      cases hz
      exact (hr k hk u hu eq.symm).ne'
    rw [(x.edge_away ej s t v).2] at hw
    by_cases ek : k = p
    · subst k
      rw [Disk.edge_act] at hu
      rcases hv with ⟨hf,_⟩ | ⟨z,hz,_,_,_,_,_,hr⟩
      · rw [hf] at hu; contradiction
      rw [hu] at hz
      cases hz
      exact (hr j hj w hw eq).ne
    rw [(x.edge_away ek s t v).2] at hu
    exact h.distinct _ hj _ hk he _ _ hw hu eq
  intro f hf
  have ho : W.ok x.mem (update f p s) := by
    apply h.joint
    intro j hj
    by_cases e : j = p
    · subst j; rw [update_self]; exact (h.fixed hp hs _).mpr rfl
    rw [update_of_ne e]
    exact ((x.edge_away e s t v).select _).mp (hf j hj)
  have hh := hf p hp
  have original (he : f p = s) : W.ok x.mem f := by rwa [← he,update_eq_self] at ho
  change W.ok x.mem f
  rcases hv with ⟨rfl,r,hr,rfl⟩ | ⟨u,rfl,hu,_⟩
  · simp [Disk.select] at hh
    rcases hh with hh | hh
    · exact original hh
    have H := g.read _ _ ho p hp r (by rw [update_self,hr])
    rwa [update_idem,← hh,update_eq_self] at H
  exact original (by simpa [Disk.select,hu] using hh)

theorem Level.edge {b : ℕ} (g : W.Good M) (h : W.Level M b x) (hp : p ∈ W.team) (hs : x.box p = {s})
    (ht : s ≠ t) (hv : W.LiveEdge M x p s t v) : W.Level M (b+1) (x.edge p s t v) := by
  have he := Disk.dim_cut (Disk.edge_cuts ht hp x v).2
  rw [Disk.edge_low hs (h.1.inactive hp hs) ht (hv.lower ht)] at he
  exact ⟨h.1.edge g hp hs ht hv,he ▸ Nat.succ_le_succ h.2⟩

end Scene

end TruthMines.Results.SetAgreement.Space
