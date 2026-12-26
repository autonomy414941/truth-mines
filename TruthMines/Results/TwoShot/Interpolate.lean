module

public import TruthMines.Results.TwoShot.Views

/-!
# Safe choices from partial and complete observations in the same execution
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

def pathScope (t : Tag P) : Prop := ∃ k, t = .side k ∨ t = .edge k

noncomputable def target (A : Atlas P T) (r : Replies P T) (H : List P) : ℕ :=
  (A.walk r).index (A.f.pick H r)

noncomputable def interpolate (A : Atlas P T) (p w : P) (l : List P) (B : Board P T) :
    Program P T (Option T.Op) :=
  let r := replies A.x B
  if ready B ∧ A.x.Real r then
    traverse (A.walk r) p (A.walk r).length (target A r (recover B w))
  else .done (A.f.pick l r p)

theorem interpolate_cost (A : Atlas P T) (p w : P) (l : List P) (B : Board P T) :
    Budget pathScope (3*A.bound) 0 (interpolate A p w l B) := by
  unfold interpolate
  dsimp only
  split
  next h =>
    exact (traverse_cost _ _ _ _).mono (by simp [pathTags_iff,pathScope]; grind)
      (Nat.mul_le_mul_left 3 (A.le _ h.2)) le_rfl
  next => exact Tree.Cost.ret _

variable {A : Atlas P T} {r : Replies P T} {B : P → Board P T}
    {w : P → P} {l H : P → List P} {out : Queries P T}

def participating (A : Atlas P T) (r : Replies P T) (B : P → Board P T) : Set P :=
  {p | ready (B p) ∧ A.x.Real r}

theorem simplify_interpolation (h : Views A.x r B w l H) (p : P) :
    interpolate A p (w p) (l p) (B p) =
      if p ∈ participating A r B then
        traverse (A.walk r) p (A.walk r).length (target A r (H (w p)))
      else .done (A.f.pick (H (w p)) r p) := by
  by_cases hp : ready (B p)
  · have eq := h.partial_eq A.f p
    rw [h.replies_eq p hp] at eq
    simp [interpolate,participating,hp,h.replies_eq p hp,h.order p hp,eq]
  · simp [interpolate,participating,hp,h.partial_eq]

theorem interpolation_runs (hv : Views A.x r B w l H)
    (h : All L pathScope (fun p => interpolate A p (w p) (l p) (B p)) a b out) :
    Batch L (participating A r B) (pathTags (A.walk r).length)
      (fun p => traverse (A.walk r) p (A.walk r).length (target A r (H (w p)))) a b out ∧
    ∀ p, p ∉ participating A r B → out p = A.f.pick (H (w p)) r p := by
  have other (p : P) (hp : p ∉ participating A r B) :
      L.Did p (.done (A.f.pick (H (w p)) r p)) (a p) (b p) (out p) := by
    have hh := h.run p trivial
    rwa [simplify_interpolation hv p,ite_eq_right hp] at hh
  refine ⟨⟨?_,?_⟩,fun p hp => (other p hp).ret.1.symm⟩
  · intro p hp
    have hh := h.run p trivial
    rwa [simplify_interpolation hv p,ite_eq_left hp] at hh
  · intro p t c ht j e rj
    obtain ⟨i,_,hi⟩ := (pathTags_iff _ _).mp rj
    obtain ⟨_,hl,hr⟩ := h.cover _ _ _ ht _ e ⟨i,hi⟩
    exact ⟨by by_contra hp; exact (other p hp).ret.2 _ hl hr _ ht,hl,hr⟩

/-- Either all actors used complete information and a good vector, or
the second actions are exactly the choices along one order, with the
corresponding first replies already observed by each actor. -/
def Compatible (A : Atlas P T) (r : Replies P T) (out : Queries P T)
    (need : P → P → Prop) : Prop :=
  (A.x.Good r out ∧ ∀ j p, need j p) ∨ ∃ l, Full l ∧ out = A.f.pick l r ∧
    ∀ j p, Before l j p → need j p

theorem interpolate_spec (hL : Start L) (hv : Views A.x r B w l H)
    (h : All L pathScope (fun p => interpolate A p (w p) (l p) (B p)) a b out) :
    Compatible A r out (fun j p => j ∈ visible (B p)) := by
  obtain ⟨run,other⟩ := interpolation_runs hv h
  obtain ⟨p₀,_⟩ := A.x.onto true
  by_cases hr : ∀ p, ready (B p)
  · refine .inl ⟨?_,fun j p => hv.all p (hr p) j⟩
    by_cases hreal : A.x.Real r
    · have hp (p : P) : p ∈ participating A r B := ⟨hr p,hreal⟩
      obtain ⟨i,hi,ho,_⟩ := traverse_spec hL ⟨_,hp p₀⟩ le_rfl run
      rw [funext fun p => ho p (hp p)]
      exact A.good r i hi
    · exact Contest.good_unreal hreal out
  · obtain ⟨p,hp⟩ := not_forall.mp hr
    have he := hv.same p hp
    refine .inr ⟨H (w p),hv.full _,?_,?_⟩
    · funext i
      by_cases hi : i ∈ participating A r B
      · obtain ⟨j,_,ho,keep⟩ := traverse_spec hL ⟨_,hi⟩ le_rfl run
        have hit := Route.at_index (A.hit r (H (w p)) (hv.full _))
        rw [ho i hi,keep _ hit.1 (fun k _ => by rw [he k]; rfl),hit.2]
      · rw [other i hi,he i]
    · intro j i hij
      rw [← he i] at hij
      exact hv.avail i j (before_closed (hv.pre i) (hv.full _).1 (hv.owns i) hij)

end Wire

end TruthMines.Results.TwoShot
