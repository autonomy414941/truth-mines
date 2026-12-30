module

public import TruthMines.Results.RegularClique.Statement

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph Finset
open scoped Classical

variable {X : Type} {I : Set (X → Bool)} {P Q : X → Prop}

lemma Literal.fixed (h : I.Nonempty) (p : Prop) : Literal I (fun _ => p) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf, fun _ => decide p, fun _ => decide_eq_true_iff⟩

lemma Literal.iff (h : Literal I P) (hc : ∀ x, P x ↔ Q x) : Literal I Q := by
  obtain ⟨f, hf, g, hg⟩ := h
  exact ⟨f, hf, g, fun x => (hg x).trans (hc x)⟩

lemma Literal.neg (h : Literal I P) : Literal I (fun x => ¬ P x) := by
  obtain ⟨f, hf, g, hg⟩ := h
  exact ⟨f, hf, fun b => !(g b), fun x => by simp [← hg x]⟩

lemma Literal.guard (h : Literal I P) (p : Prop) : Literal I (fun x => p ∧ P x) := by
  obtain ⟨f, hf, g, hg⟩ := h
  exact ⟨f, hf, fun b => decide p && g b, fun x => by simp [hg x]⟩

def Covers {Y : Type} (F : X → Y) (A : Set (Y → Bool)) (B : Set (X → Bool)) : Prop :=
  ∀ f ∈ A, ∃ g ∈ B, ∃ op : Bool → Bool, ∀ x, f (F x) = op (g x)

lemma run_subst {Y : Type} {J : Set (Y → Bool)} {s : ℕ} {A : Set (Y → Bool)}
    {F : X → Y} (init : Covers F J I) (h : Run J s A) :
    ∃ B, Run I s B ∧ Covers F A B := by
  induction h with
  | start => exact ⟨I, .start, init⟩
  | @gate s A f g _ hf hg op ih =>
    obtain ⟨B, hB, e⟩ := ih
    obtain ⟨f', hf', p, ep⟩ := e f hf
    obtain ⟨g', hg', q, eq⟩ := e g hg
    refine ⟨_, .gate hB hf' hg' (fun u v => op (p u) (q v)), ?_⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with h | ht
    · subst t
      exact ⟨_, Set.mem_insert _ _, id, fun x => by simp [ep x, eq x]⟩
    · obtain ⟨v, hv, r, ev⟩ := e _ ht
      exact ⟨v, Set.mem_insert_of_mem _ hv, r, ev⟩

lemma through {V : Type} {s : ℕ} {F : X → SimpleGraph V} (hi : I.Nonempty) (hF : Signed I F)
    {R T : SimpleGraph V → Prop} (ok : ∀ x, R (F x)) (cor : ∀ x, ¬T (F x) ↔ P x)
    (h : Computes (edges V) s R T) : Computes I (s + 1) (fun _ => True) P := by
  have init : Covers F (edges V) I := by
    rintro f (⟨u, v, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨g, hg, op, e⟩ := hF u v
      refine ⟨g, hg, op, fun x => ?_⟩
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (e x).symm)
    · obtain ⟨g, hg⟩ := hi
      exact ⟨g, hg, fun _ => b, fun _ => rfl⟩
  obtain ⟨A, f, hA, hf, e⟩ := h
  obtain ⟨B, hB, hcov⟩ := run_subst init hA
  obtain ⟨g, hg, op, eg⟩ := hcov _ hf
  refine ⟨_, _, .gate hB hg hg (fun b _ => !(op b)), Set.mem_insert _ _, ?_⟩
  intro x _
  simp [← eg x, ← cor x, ← e _ (ok x)]

end TruthMines.Results.RegularClique
