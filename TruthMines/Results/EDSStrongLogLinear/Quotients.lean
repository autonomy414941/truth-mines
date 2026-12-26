module

public import TruthMines.Results.EDSFixedAlphabet.Main
public import Mathlib.Data.Fintype.Pi

/-! Congruence quotients for the strong EDS induction. The internal
quotient hypothesis is the idempotent-class formulation used by the
actual irreducible block bridge. -/

@[expose] public section

namespace TruthMines.Results.EDSStrongLogLinear.Quotients

open TruthMines.Core.Automata
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.DFAConclusion
open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer

variable {Q A : Type*} {R : Setoid Q} (M : Automaton Q A)

def Stable : Prop := ∀ a : A, ∀ x y : Q, R.r x y → R.r (M.step x a) (M.step y a)

def quotient (h : Stable (R := R) M) : Automaton (Quotient R) A where
  step q a := Quotient.map (fun x => M.step x a) (fun {x y} hxy => h a x y hxy) q

@[simp] theorem quotient_eval_mk (h : Stable (R := R) M) (x : Q) (w : List A) :
    (quotient M h).eval (Quotient.mk R x) w = Quotient.mk R (M.eval x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change (quotient M h).eval (Quotient.mk R (M.step x a)) w =
      Quotient.mk R (M.eval (M.step x a) w)
    exact ih _

theorem eval_stable (h : Stable (R := R) M) (w : List A) {x y : Q}
    (hr : R.r x y) : R.r (M.eval x w) (M.eval y w) := by
  induction w generalizing x y with
  | nil => exact hr
  | cons a w ih => exact ih (h a x y hr)

theorem strong_quotient (h : Stable (R := R) M) (hc : M.IsStronglyConnected) :
    (quotient M h).IsStronglyConnected := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q
  obtain ⟨w,hw⟩ := hc p q
  exact ⟨w,by simp [hw]⟩

theorem sync_quotient (h : Stable (R := R) M) (hs : M.IsSynchronizing) :
    (quotient M h).IsSynchronizing := by
  obtain ⟨w,x,hx⟩ := hs
  refine ⟨w,Quotient.mk R x,?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  intro z
  simp [hx]

theorem value_stable (h : Stable (R := R) M) (t : transitionMonoid M)
    {x y : Q} (hr : R.r x y) : R.r (t.val x) (t.val y) := by
  obtain ⟨w,rfl⟩ := wordValue_surj M t
  simpa using eval_stable M h w hr

def liftValue (h : Stable (R := R) M) (t : transitionMonoid M) :
    Function.End (Quotient R) :=
  Quotient.map t.val (fun {x y} hxy => value_stable M h t (x:=x) (y:=y) hxy)

theorem lift_word (h : Stable (R := R) M) (w : List A) :
    liftValue M h (wordValue (namedLetter M) w) =
      (wordValue (namedLetter (quotient M h)) w).val := by
  funext x
  refine Quotient.inductionOn x ?_
  intro p
  change Quotient.mk R ((wordValue (namedLetter M) w).val p) =
    (wordValue (namedLetter (quotient M h)) w).val (Quotient.mk R p)
  simp

theorem lift_mem (h : Stable (R := R) M) (t : transitionMonoid M) :
    liftValue M h t ∈ transitionMonoid (quotient M h) := by
  obtain ⟨w,rfl⟩ := wordValue_surj M t
  rw [lift_word]
  exact (wordValue (namedLetter (quotient M h)) w).property

def quotientMonoid (h : Stable (R := R) M) :
    transitionMonoid M →* transitionMonoid (quotient M h) where
  toFun t := ⟨liftValue M h t, lift_mem M h t⟩
  map_one' := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)
  map_mul' s t := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)

theorem quotientMonoid_surj (h : Stable (R := R) M) :
    Function.Surjective (quotientMonoid M h) := by
  intro t
  obtain ⟨w,rfl⟩ := wordValue_surj (quotient M h) t
  exact ⟨wordValue (namedLetter M) w, Subtype.ext (lift_word M h w)⟩

theorem eds_quotient [Finite Q] (h : Stable (R := R) M)
    (he : TruthMines.EDS.GreenQuotient.IdempotentClosureDS (transitionMonoid M)) :
    TruthMines.EDS.GreenQuotient.IdempotentClosureDS (transitionMonoid (quotient M h)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Finite ↥(transitionMonoid M) := Finite.of_injective (β := Q → Q)
    (fun t : transitionMonoid M => t.val) Subtype.val_injective
  exact TruthMines.EDS.GreenQuotient.eds_surjective (quotientMonoid M h)
    (quotientMonoid_surj M h) he

theorem steer_exit [Fintype Q] [DecidableEq Q] (hSC : M.IsStronglyConnected)
    (Z : Finset Q) {x y : Q} (hx : x ∈ Z) (hy : y ∉ Z) :
    ∃ w, w.length ≤ Z.card ∧ M.eval x w ∉ Z := by
  obtain ⟨v,hv⟩ := hSC x y
  obtain ⟨w,hw,z,hz,hout⟩ :=
    M.exit_path {x} Z (Finset.singleton_subset_iff.mpr hx)
      ⟨x,Finset.mem_singleton_self x,v,by simpa [hv] using hy⟩
  have hz' := Finset.mem_singleton.mp hz
  subst z
  refine ⟨w,?_,hout⟩
  simpa using hw

theorem steer_bounded [Fintype Q] [DecidableEq Q] (hSC : M.IsStronglyConnected) (x y : Q) :
    ∃ w, w.length ≤ Fintype.card Q-1 ∧ M.eval x w = y := by
  by_cases h : x=y
  · exact ⟨[],by simp,by simpa using h⟩
  · obtain ⟨w,hw,hout⟩ := steer_exit M hSC (Finset.univ.erase y)
      (x:=x) (y:=y) (by simp [h]) (by simp)
    refine ⟨w,?_,?_⟩
    · simpa [Finset.card_erase_of_mem (Finset.mem_univ y)] using hw
    · by_contra hz
      exact hout (by simp [hz])


end TruthMines.Results.EDSStrongLogLinear.Quotients


namespace TruthMines.Results.EDSStrongLogLinear.Quotients

open TruthMines.Core.Automata

variable {Q A : Type*} {R S T U : Setoid Q}

abbrev Finer (R S : Setoid Q) : Prop :=
  ∀ ⦃x y : Q⦄, R.r x y → S.r x y

def project (h : Finer R S) : Quotient R → Quotient S :=
  Quotient.map id (fun {_ _} hr => h hr)

theorem project_surjective (h : Finer R S) : Function.Surjective (project h) := by
  intro z
  exact Quotient.inductionOn z (fun x => ⟨Quotient.mk R x,rfl⟩)

def descended (h : Finer R S) : Setoid (Quotient R) := Setoid.ker (project h)

@[simp] theorem descended_mk (h : Finer R S) (x y : Q) :
    (descended h).r (Quotient.mk R x) (Quotient.mk R y) ↔ S.r x y :=
  Quotient.eq

theorem descended_stable (M : Automaton Q A) (h : Finer R S)
    (hR : Stable (R := R) M) (hS : Stable (R := S) M) :
    Stable (R := descended h) (quotient M hR) := by
  intro a x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q hpq
  exact (descended_mk h _ _).2 (hS a p q ((descended_mk h p q).1 hpq))

noncomputable def descendEquiv (h : Finer R S) : Quotient (descended h) ≃ Quotient S := by
  refine Equiv.ofBijective (Quotient.lift (project h) (fun _ _ hxy => hxy)) ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q hpq
    exact Quotient.sound hpq
  · intro y
    obtain ⟨x,hx⟩ := project_surjective h y
    exact ⟨Quotient.mk (descended h) x,hx⟩

theorem descended_card (h : Finer R S) [Fintype (Quotient S)] [Fintype (Quotient (descended h))] :
    Fintype.card (Quotient (descended h)) = Fintype.card (Quotient S) :=
  Fintype.card_congr (descendEquiv h)

theorem project_card_le [Fintype (Quotient R)] [Fintype (Quotient S)] (h : Finer R S) :
    Fintype.card (Quotient S) ≤ Fintype.card (Quotient R) :=
  Fintype.card_le_of_surjective _ (project_surjective h)

theorem project_card_lt [Fintype (Quotient R)] [Fintype (Quotient S)] (h : Finer R S)
    {x y : Q} (hn : ¬R.r x y) (he : S.r x y) :
    Fintype.card (Quotient S) < Fintype.card (Quotient R) := by
  apply Fintype.card_lt_of_surjective_not_injective _ (project_surjective h)
  intro hi
  exact hn (Quotient.exact (hi (show Quotient.mk S x = Quotient.mk S y from Quotient.sound he)))

variable (M : Automaton Q A)

def CollapsesTo (R S : Setoid Q) (x : Q) (w : List A) : Prop :=
  ∀ y, R.r x y → S.r (M.eval x w) (M.eval y w)

theorem collapse_append {x : Q} {u v : List A}
    (h₁ : CollapsesTo M R S x u) (h₂ : CollapsesTo M S T (M.eval x u) v) :
    CollapsesTo M R T x (u ++ v) := by
  intro y h
  simpa only [Automaton.eval_append] using h₂ _ (h₁ _ h)

theorem collapse_lift (h : Finer S R) (hS : Stable (R := S) M)
    {x : Q} {w : List A}
    (hw : CollapsesTo (quotient M hS) (descended h) ⊥ (Quotient.mk S x) w) :
    CollapsesTo M R S x w := by
  intro y hy
  have he : (quotient M hS).eval (Quotient.mk S x) w =
      (quotient M hS).eval (Quotient.mk S y) w := hw _ ((descended_mk h _ _).mpr hy)
  exact Quotient.exact (by simpa only [quotient_eval_mk] using he)

theorem collapse_three {x : Q} {u v w : List A}
    (h₁ : CollapsesTo M R S x u)
    (h₂ : CollapsesTo M S T (M.eval x u) v)
    (h₃ : CollapsesTo M T U (M.eval (M.eval x u) v) w) :
    CollapsesTo M R U x ((u ++ v) ++ w) :=
  collapse_append M (collapse_append M h₁ h₂) (by simpa only [Automaton.eval_append] using h₃)

theorem zero_debt_collapses [Fintype Q] [Fintype (Quotient R)]
    (h : Fintype.card Q ≤ Fintype.card (Quotient R)) (x : Q) :
    CollapsesTo M R ⊥ x [] := by
  intro y hr
  have hj : Function.Injective (Quotient.mk R) := by
    have hs : Function.Surjective (Quotient.mk R) := fun q =>
      Quotient.inductionOn q (fun z => ⟨z,rfl⟩)
    exact ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨hs,Nat.le_antisymm h (Fintype.card_le_of_surjective (Quotient.mk R) hs)⟩).1
  exact hj (Quotient.sound hr)


end TruthMines.Results.EDSStrongLogLinear.Quotients



namespace TruthMines.Results.EDSStrongLogLinear.Quotients

open TruthMines.Core.Automata

variable {Q A : Type*} [Fintype Q] {R S T : Setoid Q} (M : Automaton Q A)

theorem bounded_three_stage [Fintype (Quotient R)] [Fintype (Quotient S)]
    [Fintype (Quotient T)] (hSR : Finer S R) (hTS : Finer T S)
    (hS : Stable (R := S) M) (L : ℕ) (x : Q)
    (h₁ : ∃ u : List A, u.length ≤ 2*(Fintype.card (Quotient S) -
          Fintype.card (Quotient R))*L ∧
        CollapsesTo (quotient M hS) (descended hSR) ⊥ (Quotient.mk S x) u)
    (h₂ : ∀ y, ∃ v : List A, v.length ≤ 2*(Fintype.card (Quotient T) -
          Fintype.card (Quotient S))*L ∧ CollapsesTo M S T y v)
    (h₃ : ∀ y, ∃ w : List A, w.length ≤ 2*(Fintype.card Q -
          Fintype.card (Quotient T))*L ∧ CollapsesTo M T ⊥ y w) :
    ∃ w : List A, w.length ≤ 2*(Fintype.card Q - Fintype.card (Quotient R))*L ∧
      CollapsesTo M R ⊥ x w := by
  obtain ⟨u,hu,hu'⟩ := h₁
  obtain ⟨v,hv,hv'⟩ := h₂ (M.eval x u)
  obtain ⟨w,hw,hw'⟩ := h₃ (M.eval (M.eval x u) v)
  refine ⟨(u ++ v) ++ w,?_,collapse_three M (collapse_lift M hSR hS hu') hv' hw'⟩
  have h₁' := project_card_le hSR
  have h₂' := project_card_le hTS
  have h₃' : Fintype.card (Quotient T) ≤ Fintype.card Q := by
    apply Fintype.card_le_of_surjective (Quotient.mk T)
    intro q
    exact Quotient.inductionOn q (fun t => ⟨t,rfl⟩)
  have hsum : (Fintype.card (Quotient S) - Fintype.card (Quotient R)) +
      (Fintype.card (Quotient T) - Fintype.card (Quotient S)) +
      (Fintype.card Q - Fintype.card (Quotient T)) =
      Fintype.card Q - Fintype.card (Quotient R) := by omega
  simp only [List.length_append]
  apply (Nat.add_le_add (Nat.add_le_add hu hv) hw).trans_eq
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_add, ← Nat.mul_add, hsum]


end TruthMines.Results.EDSStrongLogLinear.Quotients
