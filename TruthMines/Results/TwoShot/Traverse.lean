module

public import TruthMines.Results.TwoShot.Fork

/-!
# Interpolation along a walk of safe vectors
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

def pathTags : ℕ → Tag P → Prop
  | 0, _ => False
  | j+1, t => forks j t ∨ (pathTags j t ∨ False)

theorem pathTags_iff (j : ℕ) (t : Tag P) :
    pathTags j t ↔ ∃ k < j, t = .side k ∨ t = .edge k := by
  induction j with
  | zero => simp [pathTags]
  | succ j ih =>
    simp only [pathTags,ih,or_false,forks,Only,false_or]
    constructor
    · rintro (h | ⟨k,hk,h⟩)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨k,hk,h⟩
      by_cases he : k = j
      · exact .inl (he ▸ h)
      · exact .inr ⟨k,by omega,h⟩

noncomputable def traverse (g : Route P T) (p : P) : ℕ → ℕ → Program P T (Option T.Op)
  | 0, _ => .done (g.point 0 p)
  | j+1, k => (splitEdge p (g.pivot j) j k).bind fun u =>
    (traverse g p j u.1).bind fun w => .done (if u.2 then g.point (j+1) p else w)

theorem traverse_cost (g : Route P T) (p : P) (j k : ℕ) :
    Budget (pathTags j) (3*j) 0 (traverse g p j k) := by
  induction j generalizing k with
  | zero => exact ret_cost _
  | succ j ih =>
    rw [traverse,show 3*(j+1) = 3 + (3*j+0) by omega]
    exact (splitEdge_cost _ _ _ _).bind fun _ => (ih _).bind fun _ => ret_cost _

/-- All outputs are coordinates of one vertex. If all inputs coincide,
that particular vertex is used, including when a pivot is absent. -/
theorem traverse_spec {g : Route P T} {j : ℕ} {k : P → ℕ} {out : Queries P T}
    (hL : Start L) (hu : U.Nonempty) (hj : j ≤ g.length)
    (h : Batch L U (pathTags j) (fun p => traverse g p j (k p)) a b out) :
    ∃ i ≤ j, (∀ p ∈ U, out p = g.point i p) ∧
      ∀ l ≤ j, (∀ p ∈ U, k p = l) → i = l := by
  induction j generalizing k a b out with
  | zero =>
    refine ⟨0,le_rfl,?_,fun l hl _ => by omega⟩
    intro p hp
    have r := h.run p hp
    rw [traverse] at r
    exact r.ret.1.symm
  | succ j ih =>
    simp only [traverse] at h
    change Batch _ _ (fun t => forks j t ∨ (pathTags j t ∨ False)) _ _ _ _ at h
    obtain ⟨d,u,h₁,h⟩ := h.split (fun _ => (splitEdge_cost _ _ _ _).uses)
      (fun _ _ => ((traverse_cost _ _ _ _).bind fun _ => ret_cost _).uses)
      (by simp [forks,pathTags_iff,Only]; grind)
    obtain ⟨w,m,h₂,h⟩ := h.split (fun _ => (traverse_cost _ _ _ _).uses)
      (fun _ _ => trivial) (by simp)
    obtain ⟨win,hw⟩ := splitEdge_spec hL hu h₁
    obtain ⟨i,hi,ho,hs⟩ := ih (by omega) h₂
    refine ⟨if win then j+1 else i,by split <;> omega,?_,?_⟩
    · intro p hp
      have hh := (h.run p hp).ret.1.symm
      rw [hh,ho p hp]
      by_cases he : p = g.pivot j
      · rw [hw.left p hp he]
        cases win with
        | false => rfl
        | true =>
          rw [hs j le_rfl (hw.jump rfl),he]
          exact g.common j hj
      · rw [hw.same p hp he]; cases win <;> rfl
    · intro l hl hk
      obtain ⟨he,hk'⟩ := hw.keep l hl hk
      rw [he,hs _ (min_le_right _ _) hk']
      simp only [goes,decide_eq_true_eq]
      split <;> omega

end Wire

end TruthMines.Results.TwoShot
