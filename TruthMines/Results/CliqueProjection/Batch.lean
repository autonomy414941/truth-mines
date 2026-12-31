module

public import TruthMines.Results.CliqueProjection.Incidence
public import TruthMines.Results.CliqueProjection.Equality

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

variable {V : Type} {t p h k u b d r : ℕ} {F : Family t p h → SimpleGraph V}
  {E : V → V → Finset (Record t p)} {i j : Record t p}

def tagged (c : Bool) (x : Word h) (z : Option (Fin h)) : Bool := z.elim c x

lemma tag_eq {c d : Bool} {x y : Word h} (e : tagged c x = tagged d y) :
    c = d ∧ x = y := ⟨congrFun e none, funext (fun q => congrFun e (some q))⟩

/-- All records outside the chosen pair carry the opposite tag. -/
def fill (l : Fin p ↪ Word h) (i j : Record t p) (x y : Word h) : Family t p h :=
  fun a => if a = i then tagged false x else
    if a = j then tagged false y else tagged true (l a.2)

lemma fill_distinct (l : Fin p ↪ Word h) (hij : i.1 = j.1) (hne : i ≠ j)
    (x y : Word h) : Distinct (fill l i j x y) ↔ x ≠ y := by
  constructor
  · intro hf eq
    subst y
    obtain ⟨a, r⟩ := i
    obtain ⟨a', s⟩ := j
    change a = a' at hij
    subst a'
    have h0 : r ≠ s := fun h => hne (by rw [h])
    apply h0
    exact hf a (show fill l (a,r) (a,s) x x (a,r) = fill l (a,r) (a,s) x x (a,s)
      by simp [fill, h0.symm])
  · intro hxy a r s eq
    change fill l i j x y (a,r) = fill l i j x y (a,s) at eq
    unfold fill at eq
    split_ifs at eq with er er' es es'
    all_goals
      obtain ⟨ht, he⟩ := tag_eq eq
      first
      | contradiction
      | exact (hxy he.symm).elim
      | exact l.injective he
      | grind

lemma focus_sep (l : Fin p ↪ Word h) (ap : Apart E i j) (hs : Supported F E r) :
    Separated (fun x y => F (fill l i j x y)) (loc E i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w e
    unfold loc at *
    rw [hs.1 v w] at e
    exact e
  · intro v w hv x y z
    apply hs.2.2
    intro a ha
    have hne : a ≠ j := fun e => ap.2.2 v w hv (e ▸ ha)
    simp [fill, hne]
  · intro v w hv x y z
    apply hs.2.2
    intro a ha
    have hne : a ≠ i := fun e => hv (show i ∈ E v w by rwa [← e])
    simp [fill, hne]

lemma focus_cubes (l : Fin p ↪ Word h) (hp : PinTests F E b) (i j : Record t p) :
    Cubes (fun x y => F (fill l i j x y)) (loc E i) b := by
  intro v w e
  obtain ⟨S, hS, h⟩ := hp v w i e
  let T := univ.filter (fun q => some q ∈ S)
  have le : T.card ≤ S.card :=
    card_le_card_of_injOn some (fun _ hq => (mem_filter.mp hq).2)
      (fun _ _ _ _ eq => Option.some.inj eq)
  refine ⟨T, le.trans hS, fun x y z hx => ?_⟩
  have H := h (fill l i j x y) (fill l i j z y)
    (fun a ha => by simp [fill, ha]) hx
  refine H.trans ⟨fun hn q hq => ?_, ?_⟩
  · simpa [fill, tagged] using hn (some q) (mem_filter.mp hq).2
  · intro hn q hq
    cases q with
    | none => simp [fill, tagged]
    | some q => simpa [fill, tagged] using hn q (mem_filter.mpr ⟨mem_univ _, hq⟩)


lemma batch_bound : Claim.batchBound := by
  intro V inst t p h k u b d r F E ht hp hph hk hu hh hd hm hs hpins test
  obtain ⟨i, hi⟩ := small_record ht hp hs.2.1
  by_cases hsmall : (r - 1) * incidence (loc E i) < p - 1
  · left
    obtain ⟨j, ap⟩ := other_slot hs.2.1 i hsmall
    obtain ⟨l⟩ : Nonempty (Fin p ↪ Word h) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Word, Fintype.card_fun])
    have good : ∀ x y, ¬(F (fill l i j x y)).CliqueFree k ↔ x = y := by
      intro x y
      rw [test, fill_distinct l ap.1 ap.2.1, not_ne_iff]
    have cost := eq_bound V h k u b d _ _ hk hu hh hd hm (focus_sep l ap hs)
      (hpins.imp_right (fun pin => focus_cubes l pin i j)) good
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left cost (by positivity : 0 < t * p)) hi
  · right
    calc
      _ ≤ t * p * ((r - 1) * incidence (loc E i)) :=
        Nat.mul_le_mul_left _ (le_of_not_gt hsmall)
      _ = (r - 1) * (t * p * incidence (loc E i)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hi

end TruthMines.Results.CliqueProjection
