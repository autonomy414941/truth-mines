module

public import TruthMines.Results.MaximumDualVC.Hulls

/-!
# Filling cycles inside a hull

At each top vertex strictly above the intersection, choose a selected
column outside that intersection. Taking prisms in these directions moves
cycles down one layer without changing any forced label. At the bottom
only a single vertex is left.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC.Cubical

open Finset Parity

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
variable (v : Fin n → V) (d : ℕ) (O : Row n) (P : Finset (Row n))

/-- Degree, shifted so that a vertex has degree one. -/
def grade : Cell n → ℕ
  | none => 0
  | some (_, D) => D.card + 1

/-- Admissible cells in one degree with a bound on the top vertex size. -/
def layer (q k : ℕ) (i : Cell n) : Prop :=
  inside v d O P i ∧ grade i = q ∧ (∀ R D, i = some (R, D) → R.card ≤ k)

variable {v d O P} {q k : ℕ} {c : Cubes n} {R D : Row n}

theorem layer_cube : layer v d O P q k (some (R, D)) ↔
    Fits v d O P R D ∧ D.card + 1 = q ∧ R.card ≤ k := by
  simp [layer, inside, grade]

theorem layer_mono {Q : Finset (Row n)} (hs : P ⊆ Q) (i : Cell n)
    (h : layer v d O P q k i) : layer v d O Q q k i :=
  ⟨inside_mono hs _ h.1, h.2⟩

private theorem at_one_cell {K : Cell n → Prop} (hc : On K c) (a : Cell n)
    (ha : ∀ i, K i → i = a) : c = 0 ∨ c = unitCell a := by
  have hn (i : Cell n) (h : i ≠ a) : c i = 0 := by_contra fun hi => h (ha i (hc i hi))
  rcases (by decide : ∀ z : F, z = 0 ∨ z = 1) (c a) with h | h
  · left
    ext i
    exact (eq_or_ne i a).elim (fun he => he.symm ▸ h) (hn i)
  · right
    ext i
    by_cases he : i = a
    · simp [he, unitCell, h]
    · simp [unitCell, he, hn i he]

private theorem at_bottom (hc : On (layer v d O P q k) c) (hq : 0 < q)
    (hlo : k ≤ (lower O P).card) (hz : boundary c = 0) : c = 0 := by
  have h : ∀ i, layer v d O P q k i → i = some (lower O P, ∅) := by
    rintro (_ | ⟨R, D⟩) h
    · exact (hq.ne (h.2.1 : 0 = q)).elim
    · obtain ⟨hf, _, hr⟩ := layer_cube.mp h
      have he := eq_of_subset_of_card_le hf.lo (hr.trans hlo)
      have hd : D = ∅ := eq_empty_of_forall_notMem fun _ hi =>
        disjoint_left.mp hf.fixed hi (he.symm ▸ hf.directions hi)
      rw [hd, he]
  rcases at_one_cell hc _ h with h | h
  · exact h
  · rw [h] at hz
    change boundary (cube _ _) = 0 at hz
    rw [boundary_vertex] at hz
    have := congrFun hz none
    exact (by decide : (1 : F) ≠ 0) (by simpa [unitCell] using this) |>.elim

private theorem direction (hn : 0 < n) (hp : P ⊆ vectorClass v d O) (hne : P.Nonempty)
    (hk : (lower O P).card < k) :
    ∃ f : Row n → Fin n, ∀ R, R.card = k → f R ∈ select v d R ∧ f R ∉ lower O P := by
  have h (R : Row n) : ∃ i : Fin n, R.card = k → i ∈ select v d R ∧ i ∉ lower O P := by
    by_cases hr : R.card = k
    · obtain ⟨i, hi, hi'⟩ := exists_selected_outside v d R (lower_fits hp hne).row
        (fun hs => (card_le_card hs).not_gt (hr.symm ▸ hk))
      exact ⟨i, fun _ => ⟨hi, hi'⟩⟩
    · exact ⟨⟨0, hn⟩, fun h => (hr h).elim⟩
  exact Classical.axiomOfChoice h

private theorem prism_on (f : Row n → Fin n)
    (hf : ∀ R, R.card = k → f R ∈ select v d R ∧ f R ∉ lower O P)
    (hc : On (layer v d O P q k) c) :
    On (layer v d O P (q + 1) n) (prism k f c) := by
  refine hc.induct (P := fun z => On _ (prism k f z)) ?_ ?_ ?_
  · rw [map_zero]
    exact On.zero _
  · intro a b ha hb
    rw [map_add]
    exact ha.add hb
  · rintro (_ | ⟨R, D⟩) h
    · rw [prism_empty]
      exact On.zero _
    · obtain ⟨hfit, hgrade, _⟩ := layer_cube.mp h
      change On _ (prism k f (cube R D))
      rw [prism_cube]
      split
      · rename_i h
        obtain ⟨hi, hn⟩ := hf R h.1
        exact On.cell (layer_cube.mpr ⟨hfit.add_direction hi hn,
          by rw [card_insert_of_notMem h.2, hgrade], by simpa using card_le_univ R⟩)
      · exact On.zero _

private theorem lower_facets (hfit : Fits v d O P R D) (hgrade : D.card + 1 = q)
    (hr : R.card = k + 1) {x : Fin n} (hx : x ∉ D)
    (hi : x ∈ select v d R) (hn : x ∉ lower O P) :
    On (layer v d O P q k) (cube (R.erase x) D +
      ∑ i ∈ D, cube (R.erase i) (insert x (D.erase i))) := by
  have h := hfit.add_direction hi hn
  have hface (i : Fin n) (hit : i ∈ insert x D) :
      On (layer v d O P q k) (cube (R.erase i) ((insert x D).erase i)) := by
    apply On.cell
    apply layer_cube.mpr
    refine ⟨h.bottom_face hit, ?_, ?_⟩
    · rw [card_erase_of_mem hit, card_insert_of_notMem hx]
      omega
    · rw [card_erase_of_mem (h.directions hit), hr]
      omega
  apply On.add
  · simpa only [erase_insert hx] using hface x (mem_insert_self ..)
  · refine On.sum fun i hit => ?_
    have he : x ≠ i := fun hxi => hx (hxi.symm ▸ hit)
    simpa only [erase_insert_of_ne he] using hface i (mem_insert_of_mem hit)

private theorem push_on (f : Row n → Fin n)
    (hf : ∀ R, R.card = k + 1 → f R ∈ select v d R ∧ f R ∉ lower O P)
    (hc : On (layer v d O P q (k + 1)) c) :
    On (layer v d O P q k) (push (k + 1) f c) := by
  refine hc.induct (P := fun z => On (layer v d O P q k) (push (k + 1) f z)) ?_ ?_ ?_
  · simpa [push] using On.zero (layer v d O P q k)
  · intro a b ha hb
    have he : push (k + 1) f (a + b) = push (k + 1) f a + push (k + 1) f b := by
      simp only [push, map_add]
      ac_rfl
    rw [he]
    exact ha.add hb
  · rintro (_ | ⟨R, D⟩) h
    · simp only [push, boundary_empty, prism_empty, map_zero, add_zero]
      exact On.cell ⟨h.1, h.2.1, by simp⟩
    · obtain ⟨hfit, hgrade, hr⟩ := layer_cube.mp h
      change On _ (push _ _ (cube R D))
      rcases lt_or_eq_of_le hr with hr | hr
      · rw [push_below R D _ f hfit.directions hr]
        exact On.cell (layer_cube.mpr ⟨hfit, hgrade, Nat.le_of_lt_succ hr⟩)
      · by_cases hx : f R ∈ D
        · rw [push_free R D _ f hfit.directions hr hx]
          exact On.zero _
        · rw [push_fixed R D _ f hfit.directions hr hx]
          exact lower_facets hfit hgrade hr hx (hf R hr).1 (hf R hr).2

/-- Every cycle of admissible cells has a filling of the next degree within
the same hull. This includes the augmentation in degree zero. -/
theorem fill (hn : 0 < n) (hp : P ⊆ vectorClass v d O) (hne : P.Nonempty)
    (hc : On (layer v d O P q k) c) (hz : boundary c = 0) :
    ∃ w, On (layer v d O P (q + 1) n) w ∧ boundary w = c := by
  by_cases hq : q = 0
  · subst q
    have hn' : ∀ i, layer v d O P 0 k i → i = none := by
      rintro (_ | ⟨r, s⟩) h
      · rfl
      · exact (Nat.succ_ne_zero _ (layer_cube.mp h).2.1).elim
    rcases at_one_cell hc none hn' with h | h
    · exact ⟨0, On.zero _, (map_zero _).trans h.symm⟩
    · refine ⟨cube (lower O P) ∅, On.cell (layer_cube.mpr ⟨lower_fits hp hne,
        by simp, by simpa using card_le_univ (lower O P)⟩), (boundary_vertex _).trans h.symm⟩
  have pos := Nat.pos_of_ne_zero hq
  induction k generalizing c with
  | zero =>
    exact ⟨0, On.zero _, (map_zero _).trans (at_bottom hc pos (Nat.zero_le _) hz).symm⟩
  | succ k ih =>
    rcases le_or_gt (k + 1) (lower O P).card with hlo | hlo
    · exact ⟨0, On.zero _, (map_zero _).trans (at_bottom hc pos hlo hz).symm⟩
    obtain ⟨f, hf⟩ := direction hn hp hne hlo
    have he : push (k + 1) f c = c + boundary (prism (k + 1) f c) := by
      rw [push, hz, map_zero, add_zero]
    have hz' : boundary (push (k + 1) f c) = 0 := by
      rw [he, map_add, hz, boundary_twice, add_zero]
    obtain ⟨w, hw, hw'⟩ := ih (push_on f hf hc) hz'
    refine ⟨w + prism (k + 1) f c, hw.add (prism_on f hf hc), ?_⟩
    rw [map_add, hw', he, add_assoc, twice, add_zero]

end TruthMines.Results.MaximumDualVC.Cubical
