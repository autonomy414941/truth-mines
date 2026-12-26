module

public import TruthMines.Results.AmpleObstruction.Supports

/-!
# A table mapping the smaller masks inside is a relative table

For each trace in the smaller class on a domain S, some mask contained
in S decodes to that trace. Indeed, injectivity on such masks and
Pajor's inequality give surjectivity on this projection.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

variable {X : Type}

private def pad (s x : Row X) : Row X := fun i => s i && x i
private def project (D : Family X) (s : Row X) : Family X := pad s '' D

private theorem projected_sh {D : Family X} {s t : Row X}
    (ht : Sh (project D s) t) : Sh D t ∧ ∀ i, t i = true → s i = true := by
  obtain ⟨_, ⟨x, _, rfl⟩, he⟩ := ht (fun _ => true)
  have hc : ∀ i, t i = true → s i = true := fun i hi => (Bool.and_eq_true _ _).mp (he i hi) |>.1
  refine ⟨?_, hc⟩
  intro y
  obtain ⟨_, ⟨z, hz, rfl⟩, hw⟩ := ht y
  exact ⟨z, hz, fun i hi => by simpa [pad, hc i hi] using hw i hi⟩

variable [Fintype X] {A D : Family X} {f : Row X → Row X}

private theorem Table.avoids (h : Table A f) (hsub : D ⊆ A)
    (hin : ∀ t, Sh D t → f t ∈ D) {s : Row X} (hs : Gap A D s) :
    Miss D s (f s) := by
  classical
  intro z he hz
  have hm (t : Row X) (ht : Sh (project D s) t) : pad s (f t) ∈ project D s :=
    ⟨f t, hin _ (projected_sh ht).1, rfl⟩
  have sub (t : Row X) (ht : Sh (project D s) t) : Sh A t :=
    (projected_sh ht).1.mono hsub
  have hi (t u : Row X) (ht : Sh (project D s) t) (hu : Sh (project D s) u)
      (heq : pad s (f t) = pad s (f u)) : t = u := by
    by_contra hn
    obtain ⟨i, hd, hne⟩ := h.separate _ _ (sub _ ht) (sub _ hu) hn
    have hc : s i = true := by
      cases ht' : t i
      · exact (projected_sh hu).2 i (by cases hu' : u i <;> simp_all)
      · exact (projected_sh ht).2 i ht'
    exact hne (by simpa [pad, hc] using congrFun heq i)
  obtain ⟨t, ht, heq⟩ := onto_of_separating (C := project D s)
    (fun t => pad s (f t)) hm hi (pad s z) ⟨z, hz, rfl⟩
  have hst : s ≠ t := fun e => hs.2 (e.symm ▸ (projected_sh ht).1)
  obtain ⟨i, hd, hne⟩ := h.separate _ _ hs.1 (sub _ ht) hst
  have hc : s i = true := by
    by_contra hn
    have hti : t i = true := by
      cases hti : t i
      · apply False.elim
        exact hd ((Bool.not_eq_true _ ▸ hn).trans hti.symm)
      · rfl
    exact hn ((projected_sh ht).2 i hti)
  exact hne ((he i hc).trans (by simpa [pad, hc] using (congrFun heq i).symm))

theorem Table.relative (h : Table A f) (hsub : D ⊆ A)
    (hin : ∀ t, Sh D t → f t ∈ D) : Relative A D f := by
  refine ⟨fun s hs => h.cube s hs.1, fun _ hs => h.avoids hsub hin hs, ?_⟩
  intro s t hs ht i hi he
  have hn : s ≠ t := fun e => hi (congrFun e i)
  obtain ⟨j, hj, hne⟩ := h.separate _ _ hs.1 ht.1 hn
  have hji : j = i := by_contra fun h' => hj (he j h')
  rwa [← hji]

end TruthMines.Results.AmpleObstruction
