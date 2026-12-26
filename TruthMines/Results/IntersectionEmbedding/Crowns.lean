module

public import TruthMines.Results.IntersectionEmbedding.Boxes

/-!
# Localizing a crown in glued copies

The forbidden matrix has zero diagonal and ones everywhere else. Suppose
copies meet in at most one row, and in at most one column of each of two
colors. No edge may join two shared vertices. Then every four-by-four crown
lies entirely in one copy.
-/

@[expose] public section

namespace TruthMines.Results.IntersectionEmbedding

open Function

variable {R X I R' X' : Type}

def CrownFree (Z : R → X → Prop) : Prop :=
  ∀ (r : Fin 4 → R) (x : Fin 4 → X), (∀ i j, Z (r i) (x j) ↔ i ≠ j) → False

def Has {A B : Type} (f : I → A ↪ B) (p : I) (a : B) : Prop :=
  ∃ x, f p x = a

def Exclusive {A B : Type} (f : I → A ↪ B) (a : B) : Prop :=
  ∀ p q, Has f p a → Has f q a → p = q

/-- Two copies containing two distinct vertices of the same color coincide. -/
def Sparse {A B : Type} (f : I → A ↪ B) (c : B → Bool) : Prop :=
  ∀ p q x y, Has f p x → Has f q x → Has f p y → Has f q y → x ≠ y → c x = c y → p = q

private theorem two_away : ∀ a b : Fin 4, ∃ i j : Fin 4,
    i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by decide

private theorem repeated (c : Fin 4 → Bool) (a : Fin 4) :
    ∃ i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ c i = c j := by
  have three : ∀ b : Fin 4, ∃ i j k : Fin 4,
      i ≠ b ∧ j ≠ b ∧ k ≠ b ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := three a
  by_cases h : c i = c j
  · exact ⟨i, j, hij, hi, hj, h⟩
  by_cases g : c i = c k
  · exact ⟨i, k, hik, hi, hk, g⟩
  exact ⟨j, k, hjk, hj, hk, by cases ei : c i <;> cases ej : c j <;> cases ek : c k <;>
    simp_all⟩

private theorem locate (f : I → R ↪ R') (g : I → X ↪ X') (c : X' → Bool)
    (hf : Sparse f (fun _ => false)) (hg : Sparse g c)
    (r : Fin 4 → R') (x : Fin 4 → X') (hr : Injective r) (hx : Injective x)
    (he : ∀ i j, i ≠ j → ∃ p, Has f p (r i) ∧ Has g p (x j))
    (hu : ∀ i j, i ≠ j → Exclusive f (r i) ∨ Exclusive g (x j)) :
    ∃ p, (∀ i, Has f p (r i)) ∧ ∀ j, Has g p (x j) := by
  classical
  by_cases h : ∀ i, Exclusive f (r i)
  · -- Every row has an owner. Two own the same copy since they both
    -- see a pair of columns of the same color.
    have ex (i) : ∃ p, Has f p (r i) ∧ ∀ j, i ≠ j → Has g p (x j) := by
      obtain ⟨j, _, _, hji, _⟩ := two_away i i
      obtain ⟨p, hp, _⟩ := he i j (Ne.symm hji)
      refine ⟨p, hp, fun k hk => ?_⟩
      obtain ⟨q, hq, hq'⟩ := he i k hk
      rwa [h i p q hp hq]
    choose p hp hcol using ex
    obtain ⟨j, k, hjk, _, _, ht⟩ := repeated (fun j => c (x j)) 0
    obtain ⟨a, b, hab, haj, hak, hbj, hbk⟩ := two_away j k
    have eq := hg (p a) (p b) (x j) (x k) (hcol a j haj) (hcol b j hbj)
      (hcol a k hak) (hcol b k hbk) (hx.ne hjk) ht
    have all_col (l) : Has g (p a) (x l) := by
      by_cases hal : a = l
      · rw [eq, ← hal]
        exact hcol b a hab.symm
      exact hcol a l hal
    refine ⟨p a, fun i => ?_, all_col⟩
    obtain ⟨u, v, huv, hui, hvi, hcolor⟩ := repeated (fun j => c (x j)) i
    rw [hg (p a) (p i) (x u) (x v) (all_col u) (hcol i u hui.symm)
      (all_col v) (hcol i v hvi.symm) (hx.ne huv) hcolor]
    exact hp i
  · -- A shared row forces three exclusive columns. Any two exclusive
    -- columns have two common neighbors and so have the same owner.
    obtain ⟨a, ha⟩ := not_forall.mp h
    have joint (i j p q) (hi : Exclusive g (x i)) (hj : Exclusive g (x j))
        (hpi : Has g p (x i)) (hqj : Has g q (x j)) : p = q := by
      have common (t) (hti : t ≠ i) (htj : t ≠ j) : Has f p (r t) ∧ Has f q (r t) := by
        obtain ⟨s, hs, hs'⟩ := he t i hti
        obtain ⟨u, hu', hu''⟩ := he t j htj
        rw [hi p s hpi hs', hj q u hqj hu'']
        exact ⟨hs, hu'⟩
      obtain ⟨b, d, hbd, hbi, hbj, hdi, hdj⟩ := two_away i j
      obtain ⟨hb, hb'⟩ := common b hbi hbj
      obtain ⟨hd, hd'⟩ := common d hdi hdj
      exact hf p q _ _ hb hb' hd hd' (hr.ne hbd) rfl
    have ex (j) (hj : j ≠ a) := (hu a j hj.symm).resolve_left ha
    obtain ⟨b, _, _, hb, _⟩ := two_away a a
    obtain ⟨p, _, hp⟩ := he a b hb.symm
    have all_row (i) : Has f p (r i) := by
      obtain ⟨j, _, _, hj, hji, _⟩ := two_away a i
      obtain ⟨q, hq, hq'⟩ := he i j hji.symm
      rwa [joint b j p q (ex b hb) (ex j hj) hp hq']
    refine ⟨p, all_row, fun j => ?_⟩
    obtain ⟨i, _, _, hij, _⟩ := two_away j j
    obtain ⟨q, hq, hq'⟩ := he i j hij
    rcases hu i j hij with h₁ | h₂
    · rwa [h₁ p q (all_row i) hq]
    · rwa [joint b j p q (ex b hb) h₂ hp hq']

/-- Union of copies, with no additional edges. -/
def glued (Z : R → X → Prop) (f : I → R ↪ R') (g : I → X ↪ X') (s : R') (t : X') : Prop :=
  ∃ p r x, f p r = s ∧ g p x = t ∧ Z r x

variable {Z : R → X → Prop} {f : I → R ↪ R'} {g : I → X ↪ X'}

theorem glued_iff
    (hu : ∀ p r x, Z r x → Exclusive f (f p r) ∨ Exclusive g (g p x))
    (p : I) (r : R) (x : X) : glued Z f g (f p r) (g p x) ↔ Z r x := by
  refine ⟨?_, fun h => ⟨p, r, x, rfl, rfl, h⟩⟩
  rintro ⟨q, t, y, ht, hy, h⟩
  have eq : q = p := by
    rcases hu q t y h with hr | hx
    · exact hr q p ⟨t, rfl⟩ ⟨r, ht.symm⟩
    · exact hx q p ⟨y, rfl⟩ ⟨x, hy.symm⟩
  subst q
  rwa [← (f p).injective ht, ← (g p).injective hy]

theorem CrownFree.glued (hz : CrownFree Z) (c : X' → Bool)
    (hf : Sparse f (fun _ => false)) (hg : Sparse g c)
    (hu : ∀ p r x, Z r x → Exclusive f (f p r) ∨ Exclusive g (g p x)) :
    CrownFree (glued Z f g) := by
  intro r x h
  have hr : Injective r := by
    intro i j he
    by_contra hn
    have hi := (h i j).mpr hn
    rw [he] at hi
    exact (h j j).mp hi rfl
  have hx : Injective x := by
    intro i j he
    by_contra hn
    have hi := (h i j).mpr hn
    rw [← he] at hi
    exact (h i i).mp hi rfl
  have edges (i j) (hn : i ≠ j) : ∃ p, Has f p (r i) ∧ Has g p (x j) := by
    obtain ⟨p, a, b, ha, hb, _⟩ := (h i j).mpr hn
    exact ⟨p, ⟨a, ha⟩, ⟨b, hb⟩⟩
  have priv (i j) (hn : i ≠ j) : Exclusive f (r i) ∨ Exclusive g (x j) := by
    obtain ⟨p, a, b, ha, hb, hz'⟩ := (h i j).mpr hn
    rw [← ha, ← hb]
    exact hu p a b hz'
  obtain ⟨p, hp, hp'⟩ := locate f g c hf hg r x hr hx edges priv
  unfold Has at hp hp'
  choose s hs using hp
  choose t ht using hp'
  apply hz s t
  intro i j
  rw [← glued_iff hu p, hs, ht, h]

end TruthMines.Results.IntersectionEmbedding
