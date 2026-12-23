module

public import TruthMines.FregeLowerBounds.Game
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The limit of counting arguments in the Prover–Adversary game

The Prover's task in the game for a tautology `τ` is a total search problem: every labelling of
formulas that makes `τ` false violates the truth table of some connective occurrence *inside*
`τ` (`exists_defect_of_label_false`). The violations are therefore covered by at most
`|τ| · 2^(r+1)` contradictory records, `r` a bound on the arities of the basis.

Consequently an Adversary argument that only counts the labellings of a fixed family that are
still consistent with the record cannot certify more than `log₂ |τ| + r + 1` rounds, however large
the family: a `1 / (|τ| · 2^(r+1))` fraction of any family is consistent with one and the same
contradictory record (`exists_contradictory_common`). The binary-search Adversary of
`TowerAdversary.lean` is of this kind and is optimal for it. A superlogarithmic bound has to use
the structure of the surviving set, not its cardinality.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-- A labelling without truth-table violations inside `A` labels `A` by its truth value under the
labels of the variables. -/
theorem label_eq_eval_of_no_defect (ℓ : Formula B → Bool) (A : Formula B)
    (h : ∀ (o : B.Op) (args : Fin (B.arity o) → Formula B), Formula.app o args ∈ A.subs →
      ℓ (.app o args) = B.interp o fun i => ℓ (args i)) :
    ℓ A = A.eval fun n => ℓ (.var n) := by
  induction A with
  | var n => rfl
  | app o args ih =>
    rw [h o args (Formula.mem_subs_self _)]
    simp only [Formula.eval]
    congr 1
    funext i
    exact ih i fun o' args' h' => h o' args' (Formula.mem_subs_app.2 (Or.inr ⟨i, h'⟩))

/-- **Totality of the search problem.** A labelling that makes a tautology false violates the
truth table of a connective occurrence inside the tautology. -/
theorem exists_defect_of_label_false {τ : Formula B} (hτ : τ.Tautology) (ℓ : Formula B → Bool)
    (h : ℓ τ = false) :
    ∃ (o : B.Op) (args : Fin (B.arity o) → Formula B), Formula.app o args ∈ τ.subs ∧
      ℓ (.app o args) = !B.interp o fun i => ℓ (args i) := by
  by_contra hno
  have key : ∀ (o : B.Op) (args : Fin (B.arity o) → Formula B), Formula.app o args ∈ τ.subs →
      ℓ (.app o args) = B.interp o fun i => ℓ (args i) := by
    intro o args hmem
    by_contra hne
    refine hno ⟨o, args, hmem, ?_⟩
    cases h1 : ℓ (.app o args) <;> cases h2 : B.interp o (fun i => ℓ (args i)) <;>
      simp_all
  have := label_eq_eval_of_no_defect ℓ τ key
  rw [h, hτ] at this
  exact Bool.noConfusion this

/-- The record of the labels of a formula and of its immediate subformulas. -/
def localRecord (ℓ : Formula B → Bool) : Formula B → Record B
  | .var n => [(.var n, ℓ (.var n))]
  | .app o args => (.app o args, ℓ (.app o args)) :: List.ofFn fun j => (args j, ℓ (args j))

theorem label_of_mem_localRecord {ℓ : Formula B → Bool} {A : Formula B} {x : Formula B × Bool}
    (hx : x ∈ localRecord ℓ A) : ℓ x.1 = x.2 := by
  cases A with
  | var n =>
    rw [localRecord, List.mem_singleton] at hx
    rw [hx]
  | app o args =>
    rw [localRecord, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      rfl

theorem contradictory_localRecord {ℓ : Formula B → Bool} {o : B.Op}
    {args : Fin (B.arity o) → Formula B}
    (h : ℓ (.app o args) = !B.interp o fun i => ℓ (args i)) :
    Contradictory (localRecord ℓ (.app o args)) := by
  refine Or.inr ⟨o, args, fun i => ℓ (args i), fun i => ?_, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  · rw [← h]
    exact List.mem_cons_self

open Classical in
/-- Over a family of labellings, the local record at a fixed formula takes at most `2^(r+1)`
values. -/
theorem card_image_localRecord_le {ι : Type} [Fintype ι] {r : ℕ} (hr : ∀ o, B.arity o ≤ r)
    (ℓ : ι → Formula B → Bool) (A : Formula B) :
    (Finset.univ.image fun i => localRecord (ℓ i) A).card ≤ 2 ^ (r + 1) := by
  cases A with
  | var n =>
    have hsub : (Finset.univ.image fun i => localRecord (ℓ i) (.var n)) ⊆
        (Finset.univ : Finset Bool).image fun b => [((Formula.var n : Formula B), b)] := by
      intro ρ hρ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
      exact Finset.mem_image.2 ⟨ℓ i (.var n), Finset.mem_univ _, rfl⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset Bool).card := Finset.card_image_le
      _ = 2 ^ 1 := by simp
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  | app o args =>
    have hsub : (Finset.univ.image fun i => localRecord (ℓ i) (.app o args)) ⊆
        (Finset.univ : Finset (Bool × (Fin (B.arity o) → Bool))).image fun p =>
          ((Formula.app o args, p.1) :: List.ofFn fun j => (args j, p.2 j) : Record B) := by
      intro ρ hρ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
      exact Finset.mem_image.2
        ⟨(ℓ i (.app o args), fun j => ℓ i (args j)), Finset.mem_univ _, rfl⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Bool × (Fin (B.arity o) → Bool))).card := Finset.card_image_le
      _ = 2 ^ (B.arity o + 1) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, pow_succ, mul_comm]
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by have := hr o; omega)

/-- **Counting stops at `log |τ|` rounds.** Among any finite family of labellings that make a
tautology `τ` false, at least a `1 / (|τ| · 2^(r+1))` fraction is consistent with one and the same
contradictory record, where `r` bounds the arities of the basis. The family may list a labelling
several times, so this covers weighted counting as well. -/
theorem exists_contradictory_common {ι : Type} [Fintype ι] {τ : Formula B} (hτ : τ.Tautology)
    {r : ℕ} (hr : ∀ o, B.arity o ≤ r) (ℓ : ι → Formula B → Bool) (h : ∀ i, ℓ i τ = false) :
    ∃ ρ : Record B, Contradictory ρ ∧
      Fintype.card ι ≤ τ.size * 2 ^ (r + 1) *
        (Finset.univ.filter fun i => ∀ x ∈ ρ, ℓ i x.1 = x.2).card := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨[(τ, true), (τ, false)], Or.inl ⟨τ, by simp, by simp⟩, by simp⟩
  choose o args hmem hdef using fun i => exists_defect_of_label_false hτ (ℓ i) (h i)
  set R : ι → Record B := fun i => localRecord (ℓ i) (.app (o i) (args i)) with hR
  set S : Finset (Record B) :=
    τ.subs.toFinset.biUnion fun A => Finset.univ.image fun i => localRecord (ℓ i) A with hSdef
  have hRS : ∀ i, R i ∈ S := fun i =>
    Finset.mem_biUnion.2 ⟨_, List.mem_toFinset.2 (hmem i),
      Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hS : S.card ≤ τ.size * 2 ^ (r + 1) := by
    calc S.card ≤ ∑ A ∈ τ.subs.toFinset,
          (Finset.univ.image fun i => localRecord (ℓ i) A).card := Finset.card_biUnion_le
      _ ≤ τ.subs.toFinset.card • 2 ^ (r + 1) :=
          Finset.sum_le_card_nsmul _ _ _ fun A _ => card_image_localRecord_le hr ℓ A
      _ ≤ τ.size * 2 ^ (r + 1) := by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _
            ((List.toFinset_card_le _).trans (le_of_eq (Formula.subs_length τ)))
  obtain ⟨i₀⟩ := hι
  obtain ⟨ρ, -, hmax⟩ := Finset.exists_max_image S
    (fun ρ => (Finset.univ.filter fun i => R i = ρ).card) ⟨R i₀, hRS i₀⟩
  have hN : Fintype.card ι ≤ S.card * (Finset.univ.filter fun i => R i = ρ).card := by
    calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
      _ = ∑ ρ' ∈ S, (Finset.univ.filter fun i => R i = ρ').card :=
          Finset.card_eq_sum_card_fiberwise fun i _ => hRS i
      _ ≤ ∑ _ρ' ∈ S, (Finset.univ.filter fun i => R i = ρ).card :=
          Finset.sum_le_sum fun ρ' h' => hmax ρ' h'
      _ = S.card * (Finset.univ.filter fun i => R i = ρ).card := by
          rw [Finset.sum_const, smul_eq_mul]
  have hne : (Finset.univ.filter fun i => R i = ρ).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.card_empty, mul_zero] at hN
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
    omega
  obtain ⟨i, hi⟩ := hne
  have hiρ : R i = ρ := (Finset.mem_filter.1 hi).2
  refine ⟨ρ, ?_, hN.trans (Nat.mul_le_mul hS (Finset.card_le_card fun j hj => ?_))⟩
  · rw [← hiρ]
    exact contradictory_localRecord (hdef i)
  · have hjρ : R j = ρ := (Finset.mem_filter.1 hj).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => ?_⟩
    rw [← hjρ] at hx
    exact label_of_mem_localRecord hx

end TruthMines.FregeLowerBounds
