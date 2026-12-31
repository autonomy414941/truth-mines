module

public import TruthMines.Results.CliqueProjection.Grid

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

open RegularClique

variable {a c p h g q b : ℕ}

/-- Recover one list and two different record names from a full clique. -/
lemma names {e : Layout h g q b} {x : Table a c p h}
    {f : ClassId g q → Node a c p g q b}
    (hf : Along (arrayGraph e x) f) (hl : ∀ i, label (f i) = i) (hg : 0 < g) :
    ∃ i s t, s ≠ t ∧ ∀ (d : Bool) (v : Fin g),
      f (.inl (d,v)) = .inl ((d,v), i, if d then t else s) := by
  have hr : ∀ y : Bool × Fin g, ∃ i s, f (.inl y) = .inl (y,i,s) := by
    intro y
    have h := hl (.inl y)
    rcases hy : f (.inl y) with ⟨z,i,s⟩|v
    · rw [hy] at h
      exact ⟨i, s, by rw [show z = y from Sum.inl.inj h]⟩
    · rw [hy] at h
      cases h
  choose i s he using hr
  let z : Fin g := ⟨0,hg⟩
  have hs (d : Bool) (v : Fin g) :
      i (d,v) = i (d,z) ∧ s (d,v) = s (d,z) := by
    by_cases ve : v = z
    · simp [ve]
    have edge := hf (.inl (d,v)) (.inl (d,z)) (by simp [ve])
    rw [he, he] at edge
    exact ⟨edge.2.1, edge.2.2.mp rfl⟩
  have pair := hf (.inl (false,z)) (.inl (true,z)) (by simp)
  rw [he, he] at pair
  have cross : i (true,z) = i (false,z) := pair.2.1.symm
  have ne : s (false,z) ≠ s (true,z) := fun t => Bool.false_ne_true (pair.2.2.mpr t)
  refine ⟨i (false,z), s (false,z), s (true,z), ne, ?_⟩
  intro d v
  rw [he, (hs d v).1, (hs d v).2]
  cases d
  · rfl
  · rw [cross]
    rfl

lemma columns {e : Layout h g q b} {x : Table a c p h}
    {f : ClassId g q → Node a c p g q b}
    (hf : Along (arrayGraph e x) f) (hl : ∀ i, label (f i) = i) (hq : 0 < q) :
    ∃ (j : Fin c) (Z : Fin q → Fin g → Fin b → Bool), ∀ z : Fin q, f (.inr z) = .inr (z, j, Z z) := by
  have hr : ∀ y : Fin q, ∃ j Z, f (.inr y) = .inr (y,j,Z) := by
    intro y
    have h := hl (.inr y)
    rcases hy : f (.inr y) with v|⟨z,j,Z⟩
    · rw [hy] at h
      cases h
    · rw [hy] at h
      exact ⟨j, Z, by rw [show z = y from Sum.inr.inj h]⟩
  choose j Z he using hr
  let z : Fin q := ⟨0,hq⟩
  refine ⟨j z, Z, fun y => ?_⟩
  by_cases eq : y = z
  · subst y
    exact he z
  have t := hf (.inr y) (.inr z) (fun p => eq (Sum.inr.inj p))
  rw [he, he] at t
  rw [he, show j y = j z from t.2]


lemma recovered {e : Layout h g q b} {x : Table a c p h}
    (hg : 0 < g) (hq : 0 < q) (cover : ∀ n : Fin h, ∃ y, e y = some n)
    (hit : ¬(arrayGraph e x).CliqueFree (2 * g + q)) : ¬Fresh x := by
  obtain ⟨f, hf, hl⟩ := transversal hit
  obtain ⟨i, s, t, ne, rows⟩ := names hf hl hg
  obtain ⟨j, Z, cols⟩ := columns hf hl hq
  intro fresh
  apply ne
  apply fresh i j
  funext n
  obtain ⟨⟨⟨v,z⟩,l⟩, hread⟩ := cover n
  have es := hf (.inl (false,v)) (.inr z) (by simp)
  have et := hf (.inl (true,v)) (.inr z) (by simp)
  rw [rows, cols] at es et
  have ha : scan e x i j s z v l = Z z v l := es l
  have hb : scan e x i j t z v l = Z z v l := et l
  simpa [scan, hread] using ha.trans hb.symm

lemma certified (e : Layout h g q b) {x : Table a c p h}
    {i : Fin a} {j : Fin c} {s t : Fin p} (hne : s ≠ t)
    (eq : (fun n => x (i, j, s, n)) = fun n => x (i, j, t, n)) :
    ¬(arrayGraph e x).CliqueFree (2 * g + q) := by
  let f : ClassId g q → Node a c p g q b := Sum.elim
    (fun y => .inl (y, i, if y.1 then t else s))
    (fun z => .inr (z, j, scan e x i j s z))
  have rowCol (y : Bool × Fin g) (z : Fin q) :
      (arrayGraph e x).Adj (f (.inl y)) (f (.inr z)) := by
    intro l
    change scan e x i j (if y.1 then t else s) z y.2 l = scan e x i j s z y.2 l
    unfold scan
    split
    · rw [eq]
    · rfl
  have hf : Along (arrayGraph e x) f := by
    rintro (y|y) (z|z) diff
    · refine ⟨fun he => diff (congrArg Sum.inl he), rfl, ?_⟩
      change y.1 = z.1 ↔ (if y.1 then t else s) = (if z.1 then t else s)
      cases hy : y.1 <;> cases hz : z.1 <;> simp [hne, hne.symm]
    · exact rowCol y z
    · exact (rowCol z y).symm
    · exact ⟨fun he => diff (congrArg Sum.inr he), rfl⟩
  exact hf.large (by simp [ClassId])

lemma detects (e : Layout h g q b) (hg : 0 < g) (hq : 0 < q)
    (cover : ∀ n : Fin h, ∃ y, e y = some n) (x : Table a c p h) :
    (arrayGraph e x).CliqueFree (2 * g + q) ↔ Fresh x := by
  constructor
  · intro free i j s t eq
    exact by_contra fun hne => certified e (i := i) (j := j) hne eq free
  · intro fresh
    exact by_contra fun hit => recovered hg hq cover hit fresh

end TruthMines.Results.CliqueProjection
