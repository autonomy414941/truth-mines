module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceContact
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceCollisions

/-!
# A four-face hub forces incompatible rim chords

At the alternating pentagon/hexagon hub, the outer hexagon through the
first spoke end contributes a four-step path. Its first rim contact
forces a particular chord. The opposite chord together with this one
forms an octagon.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

def HubSites (t : Fin 15) : Prop := 4 ≤ t.val ∧ t.val ≤ 9

private theorem fromJ_table {t : Fin 15} {k : ℕ} (ht : HubSites t)
    (hk₀ : 0 < k) (hk₂ : k ≤ 2) (hOK : ¬ (k = 1 ∧ t = 4)) :
    ∃ path, ClosesDyadic hubRimEdge 13 t k path := by
  rcases ht with ⟨htl, htu⟩
  let i : Fin 6 := ⟨t.val - 4, by omega⟩
  let j : Fin 2 := ⟨k - 1, by omega⟩
  have hit : (⟨4 + i.val, by have := i.isLt; omega⟩ : Fin 15) = t :=
    Fin.ext (by dsimp [i]; omega)
  have hjk : j.val + 1 = k := by dsimp [j]; omega
  have hperm : ¬ (j.val = 0 ∧ i.val = 0) := by
    rintro ⟨hJ, hI⟩
    apply hOK
    exact ⟨by omega, Fin.ext (by have := congrArg Fin.val hit; dsimp at this; omega)⟩
  exact ⟨hubFromJ i j, by simpa only [hit, hjk] using hub_rim_paths_from_j i j hperm⟩

private theorem fromA_table_one {t : Fin 15} (ht : HubSites t) (h5 : t ≠ 5) (h9 : t ≠ 9) :
    ∃ path, ClosesDyadic hubRimEdge 1 t 1 path := by
  rcases ht with ⟨htl, htu⟩
  let i : Fin 6 := ⟨t.val - 4, by omega⟩
  have hit : (⟨4 + i.val, by have := i.isLt; omega⟩ : Fin 15) = t :=
    Fin.ext (by dsimp [i]; omega)
  have hperm : ¬ ((0 : Fin 2).val = 0 ∧ (i.val = 1 ∨ i.val = 5)) := by
    rintro ⟨_, hI | hI⟩
    · exact h5 (Fin.ext (by have := congrArg Fin.val hit; dsimp at this; omega))
    · exact h9 (Fin.ext (by have := congrArg Fin.val hit; dsimp at this; omega))
  refine ⟨hubFromA i 0, ?_⟩
  have h := hub_rim_paths_from_a i 0 hperm
  rw [hit] at h
  exact h

private theorem hub_long_rim_path :
    ClosesDyadic hubRimEdge 13 1 4 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1] := by
  decide

theorem four_face_hub_exterior_forces_chord {V : Type*} {G : SimpleGraph V}
    (f : Fin 15 → V) (hf : Function.Injective f)
    (hEdge : ∀ u v, hubRimEdge u v = true → G.Adj (f u) (f v))
    (p : G.Walk (f 13) (f 1)) (hp : p.IsPath) (hLen : p.length = 4)
    (hSites : HasAllowedContacts f p HubSites) (hNo : ¬ HasShortDyadicCycle G) :
    G.Adj (f 13) (f 4) := by
  classical
  by_cases h₁ : p.getVert 1 ∈ Set.range f
  · obtain ⟨t, ht⟩ := h₁
    by_cases hT : t = 4
    · subst t
      simpa only [SimpleGraph.Walk.getVert_zero, Nat.zero_add, ← ht] using
        p.adj_getVert_succ (i := 0) (by omega)
    · obtain ⟨path, hpath⟩ := fromJ_table (hSites 1 (by decide) (by omega) t ht.symm)
        (k := 1) (by decide) (by decide) (fun hh => hT hh.2)
      exact False.elim (hNo (first_contact_forces_dyadic f hf hEdge p hp 1 (by omega) ht
        (by intro j hj hlt; omega) hpath))
  by_cases h₂ : p.getVert 2 ∈ Set.range f
  · obtain ⟨t, ht⟩ := h₂
    obtain ⟨path, hpath⟩ := fromJ_table (hSites 2 (by decide) (by omega) t ht.symm)
      (k := 2) (by decide) (by decide) (by omega)
    exact False.elim (hNo (first_contact_forces_dyadic f hf hEdge p hp 2 (by omega) ht
      (by
          intro j hj hlt
          have he : j = 1 := by omega
          simpa only [he] using h₁) hpath))
  by_cases h₃ : p.getVert 3 ∈ Set.range f
  · obtain ⟨t, ht⟩ := h₃
    have htable : ∃ path, ClosesDyadic hubRimEdge 13 t 3 path := by
      by_cases h5 : t = 5
      · subst t
        exact ⟨_, hub_rim_length_three_contacts.1⟩
      by_cases h9 : t = 9
      · subst t
        exact ⟨_, hub_rim_length_three_contacts.2⟩
      obtain ⟨path, hpath⟩ :=
        fromA_table_one (hSites 3 (by decide) (by omega) t ht.symm) h5 h9
      have hRev : f t = p.reverse.getVert 1 := by
        rw [SimpleGraph.Walk.getVert_reverse, hLen]
        exact ht
      exact False.elim (hNo (first_contact_forces_dyadic f hf hEdge p.reverse hp.reverse 1
        (by simp [hLen]) hRev (by intro j hj hlt; omega) hpath))
    obtain ⟨path, hpath⟩ := htable
    exact False.elim (hNo (first_contact_forces_dyadic f hf hEdge p hp 3 (by omega) ht
      (by
        intro j hj hlt
        have he : j = 1 ∨ j = 2 := by omega
        rcases he with rfl | rfl <;> assumption)
      hpath))
  have hEnd : f 1 = p.getVert 4 := by rw [← hLen, SimpleGraph.Walk.getVert_length]
  exact False.elim (hNo (first_contact_forces_dyadic f hf hEdge p hp 4 (by omega) hEnd
    (by
      intro j hj hlt
      have he : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases he with rfl | rfl | rfl <;> assumption) hub_long_rim_path))

def two_chord_hub_edge (a b : Fin 15) : Bool :=
  hubRimEdge a b || decide
    ((a = 13 ∧ b = 4) ∨ (a = 4 ∧ b = 13) ∨ (a = 6 ∧ b = 11) ∨ (a = 11 ∧ b = 6))

theorem two_forced_chords_hub_C8 {V : Type*} {G : SimpleGraph V}
    (f : Fin 15 → V) (hf : Function.Injective f)
    (hEdge : ∀ u v, hubRimEdge u v = true → G.Adj (f u) (f v))
    (h₁ : G.Adj (f 13) (f 4)) (h₂ : G.Adj (f 6) (f 11)) : HasCycleLength G 8 := by
  have hE (a b : Fin 15) (h : two_chord_hub_edge a b = true) : G.Adj (f a) (f b) := by
    simp only [two_chord_hub_edge, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hEdge _ _ h
    · exact h₁
    · exact h₁.symm
    · exact h₂
    · exact h₂.symm
  have hWalk : CheckedOctagon two_chord_hub_edge 4 13 [4, 3, 14, 7, 6, 11, 12, 13] := by decide
  exact checkedOctagon_realizes f (fun _ _ _ _ h => hf h) hE hWalk

def hubHalfTurn (a : Fin 15) : Fin 15 :=
  if a = 14 then 14 else ⟨(a.val + 7) % 14, lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩

theorem hubHalfTurn_involution : Function.Involutive hubHalfTurn := by
  intro a
  fin_cases a <;> decide

theorem hubHalfTurn_edge (a b : Fin 15) :
    hubRimEdge (hubHalfTurn a) (hubHalfTurn b) = hubRimEdge a b := by
  fin_cases a <;> fin_cases b <;> decide

theorem four_face_hub_two_exteriors_has_dyadic {V : Type*} {G : SimpleGraph V}
    (f : Fin 15 → V) (hf : Function.Injective f)
    (hEdge : ∀ u v, hubRimEdge u v = true → G.Adj (f u) (f v))
    (p : G.Walk (f 13) (f 1)) (hp : p.IsPath) (hLen : p.length = 4)
    (hSites : HasAllowedContacts f p HubSites)
    (q : G.Walk (f (hubHalfTurn 13)) (f (hubHalfTurn 1))) (hq : q.IsPath) (hqLen : q.length = 4)
    (hqSites : HasAllowedContacts (f ∘ hubHalfTurn) q HubSites) : HasShortDyadicCycle G := by
  by_contra hNo
  have ha := four_face_hub_exterior_forces_chord f hf hEdge p hp hLen hSites hNo
  have hTurn : ∀ u v, hubRimEdge u v = true → G.Adj ((f ∘ hubHalfTurn) u) ((f ∘ hubHalfTurn) v) := by
    intro u v huv
    exact hEdge _ _ (by rwa [hubHalfTurn_edge])
  have hb := four_face_hub_exterior_forces_chord (f ∘ hubHalfTurn)
    (hf.comp hubHalfTurn_involution.injective) hTurn q hq hqLen hqSites hNo
  exact hNo (Or.inr (Or.inl (two_forced_chords_hub_C8 f hf hEdge ha hb)))

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
