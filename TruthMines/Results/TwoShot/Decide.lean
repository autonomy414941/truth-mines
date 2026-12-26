module

public import TruthMines.Results.TwoShot.Decode

/-!
# All decisions select the proposal of the first team
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

variable {A : Atlas P T} {dec : Decode P T} {out : P → Bool}

noncomputable def value (x : Contest P T) (B : Board P T) (win : Bool) : Bool :=
  decide (∃ i, x.team i = win ∧ (B (i,.proposal)).2 = .bit true)

noncomputable def judge (x : Contest P T) : Decode P T :=
  fun p z B => value x B (winner x B p z)

theorem value_eq {x : Contest P T} {values : Bool → Bool} {t : P → ℕ} {k : ℕ} {w : P}
    (post : Posted L Set.univ .proposal (fun p => .bit (values (x.team p))) t)
    (ht : t w < k) (hk : k ≤ L.len) :
    value x (L.mem k).regs (x.team w) = values (x.team w) := by
  cases e : values (x.team w) with
  | true =>
    apply decide_eq_true
    exact ⟨w,rfl,by rw [post _ _ hk,ite_eq_left ⟨trivial,ht⟩]; simp [e]⟩
  | false =>
    apply decide_eq_false
    rintro ⟨p,hp,h⟩
    rw [post _ _ hk] at h
    split at h
    · simp [hp,e] at h
    · contradiction

noncomputable def algorithm (A : Atlas P T) (p : P) (v : Bool) : Program P T Bool :=
  (nominate A.x p v).bind fun _ => play A (judge A.x) p

def allTags (A : Atlas P T) (j : Tag P) := nomTags j ∨ playTags A.actors j

theorem algorithm_cost (A : Atlas P T) (p : P) (v : Bool) :
    Budget (allTags A) (2 + playing A) 2 (algorithm A p v) :=
  (nom_cost _ _ _).bind fun _ => play_cost _ _ _

theorem agreement [Fintype P] {input : P → Bool} (hL : Start L) (init : cell L 0 = A.x.start)
    (h : All L (allTags A) (fun p => algorithm A p (input p)) a b out) :
    ∃ d, (∃ q, input q = d) ∧ ∀ p, out p = d := by
  unfold All allTags algorithm at h
  obtain ⟨_,m,h₁,h₂⟩ := h.split (fun _ => (nom_cost _ _ _).uses)
    (fun _ _ => (play_cost _ _ _).uses)
    (by simp [nomTags,playTags,planTags,collectTags,catalogTags_iff,lockTags_iff,pathScope,Only])
  obtain ⟨values,t,hv,ht,post⟩ := nominate_spec hL h₁
  obtain ⟨E⟩ := session_of_play hL h₂
  obtain ⟨p₀,_⟩ := A.x.onto true
  obtain ⟨w,_,hw⟩ := Finset.exists_min_image Finset.univ E.f ⟨p₀,by simp⟩
  have minFirst (p : P) := hw p (Finset.mem_univ _)
  refine ⟨values (A.x.team w),hv _,?_⟩
  intro p
  have he := (E.timing p).2.2.2.2.2.le
  rw [(E.trace p).decision]
  simp only [judge]
  rw [winner_eq E.posted.ok (E.accurate he)
    (E.possible init minFirst p)]
  refine value_eq post ?_ he
  have := minFirst p
  have := ht w
  have := E.timing w
  have := E.timing p
  omega

end Wire

end TruthMines.Results.TwoShot
