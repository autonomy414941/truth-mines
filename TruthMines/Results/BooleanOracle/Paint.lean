-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Window

/-!
# Installing a finite board in the length-indexed oracle

Replace all positions in each represented room. A position which does not
encode a word of the finite alphabet must be cleared, even if the default
oracle had marked it. Other rooms, including all earlier lengths, are frozen.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
open Switch
noncomputable section
variable {n T m : ℕ} {P : Library} {A : Table}
  {g : Rule (Row n) (Header n T) (Word n)} {i : Row n} {v : BoardAt n T}

open Classical in
def paint (A : Table) (v : BoardAt n T) : Table := fun p ↦
  if he : ∃ a : LocalPoint n T, point a = p then v he.choose
  else if ∃ u : LocalRoom n T, room u = p.1 then false else A p

lemma paint_at (A : Table) (v : BoardAt n T) (a : LocalPoint n T) :
    paint A v (point a) = v a := by
  classical
  have he : ∃ b : LocalPoint n T, point b = point a := ⟨a,rfl⟩
  rw [paint,dite_eq_left he]
  exact congrArg v (point_injective he.choose_spec)

lemma paint_outside {p : Point} (ha : ∀ u : LocalRoom n T, room u ≠ p.1) :
    paint A v p = A p := by
  classical
  have he : ¬ ∃ a : LocalPoint n T, point a = p :=
    fun ⟨a,h⟩ ↦ ha a.1 (congrArg Prod.fst h)
  simp [paint,he,not_exists.mpr ha]

lemma paint_cases (A : Table) (n T : ℕ) (p : Point) :
    (∃ a : LocalPoint n T, point a = p ∧ ∀ v, paint A v p = v a) ∨
    (∃ b : Bool, ∀ v : BoardAt n T, paint A v p = b) := by
  classical
  by_cases he : ∃ a : LocalPoint n T, point a = p
  · obtain ⟨a,rfl⟩ := he
    exact .inl ⟨a,rfl,fun v ↦ paint_at A v a⟩
  · exact .inr ⟨if ∃ u : LocalRoom n T, room u = p.1 then false else A p,
      fun v ↦ by simp only [paint,dite_eq_right he]⟩

lemma paint_short (A : Table) (n T : ℕ) (p : Point) :
    FullQuery 1 (fun v : BoardAt n T ↦ paint A v p) := by
  rcases paint_cases A n T p with ⟨a,_,ha⟩|⟨b,hb⟩
  · rw [show (fun v : BoardAt n T ↦ paint A v p) = fun v ↦ v a from funext ha]
    exact projection _
  · exact full_const _ hb

lemma paint_below (A : Table) (v : BoardAt n T) (hm : m < n) : Agree m A (paint A v) := by
  intro p hp
  symm
  apply paint_outside
  intro u he
  have h := room_lower u
  rw [he] at h
  omega

lemma paint_word (A : Table) (v : BoardAt n T) (u : LocalRoom n T) (l : ℕ) :
    paint A v (room u,l) = true ↔ ∃ w, loc w = l ∧ v (u,w) = true := by
  classical
  constructor
  · intro he
    have hh : ∃ a : LocalPoint n T, point a = (room u,l) := by
      by_contra hn
      have hu : ∃ b : LocalRoom n T, room b = room u := ⟨u,rfl⟩
      simp [paint,hn,hu] at he
    obtain ⟨⟨b,w⟩,hb⟩ := hh
    have heq : b = u := room_injective (congrArg Prod.fst hb)
    subst b
    rw [← hb,paint_at] at he
    exact ⟨w,congrArg Prod.snd hb,he⟩
  · rintro ⟨w,rfl,hw⟩
    exact (paint_at A v (u,w)).trans hw

lemma paint_occupied (A : Table) (v : BoardAt n T) (u : LocalRoom n T) :
    Occupied (paint A v) (room u) ↔ ∃ w, v (u,w) = true := by
  unfold Occupied
  simp_rw [paint_word]
  constructor
  · rintro ⟨l,w,_,he⟩; exact ⟨w,he⟩
  · rintro ⟨w,he⟩; exact ⟨loc w,w,rfl,he⟩

lemma paint_orderly (A : Table) (hv : Legal g v i) (hn : 1 ≤ n) (u : LocalRoom n T) :
    Orderly (paint A v) (room u) := by
  constructor
  · intro l hl
    obtain ⟨w,rfl,_⟩ := (paint_word _ _ _ _).mp hl
    exact loc_fits hn u w
  · intro l m hl hm
    obtain ⟨w,rfl,hw⟩ := (paint_word _ _ _ _).mp hl
    obtain ⟨w',rfl,hw'⟩ := (paint_word _ _ _ _).mp hm
    exact congrArg loc (hv.unique _ _ _ hw hw')

lemma paint_missing (A : Table) (hv : Legal g v i) : Missing (paint A v) n i :=
  fun j ↦ (paint_occupied A v (.inl j)).trans (hv.rows j)

theorem paint_prefix (ha : Prefix P T A) (hn : 1 ≤ n) (hv : Legal g v i)
    (hg : ∀ h : Header n T, g h v = P.answer h.val (paint A v)) :
    Prefix P T (paint A v) := by
  constructor
  · intro b ht
    by_cases he : ∃ u : LocalRoom n T, room u = b
    · obtain ⟨u,rfl⟩ := he
      exact paint_orderly A hv hn u
    · have h1 (l : ℕ) : paint A v (b,l) = A (b,l) := paint_outside (not_exists.mp he)
      simpa only [Orderly,h1] using ha.clean b ht
  · intro j hj ht
    by_cases he : j = n
    · subst j
      exact ⟨i,paint_missing A hv⟩
    · obtain ⟨i',hi⟩ := ha.rows j hj ht
      refine ⟨i',fun l ↦ ?_⟩
      have h1 (w : ℕ) : paint A v (raw j l,w) = A (raw j l,w) := by
        apply paint_outside
        rintro (b|⟨z,q⟩) <;> simp [room,slot,raw,Ne.symm he]
      simpa only [Occupied,h1] using hi l
  · intro z hz
    by_cases he : n ≤ pad z.1
    · let h : Header n T := ⟨z,mem_active.mpr ⟨he,hz⟩⟩
      change P.answer h.val (paint A v) = true ↔
        Occupied (paint A v) (room (.inr (h,false))) ∧
        ¬Occupied (paint A v) (room (.inr (h,true)))
      rw [← hg,paint_occupied,paint_occupied]
      exact hv.decode h
    · exact (paint_below A v (lt_of_not_ge he)).decodes le_rfl (ha.codes z hz)

end
end TruthMines.Results.BooleanOracle.Oracle
