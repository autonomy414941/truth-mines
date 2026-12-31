/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Computability.RE
public import Mathlib.Computability.Reduce

/-!
# The Arithmetical Hierarchy

This module defines the classical Kleene–Mostowski arithmetical hierarchy
(`IsSigma0`, `IsPi0`, `IsDelta0`) for predicates `P : ℕ → Prop`, anchored at computable
predicates (`ComputablePred`) at level `0` and alternating existential and universal number
quantifiers via `Nat.pair`, and proves its fundamental structural properties:

1. **Complement duality** (`isSigma0_iff_isPi0_not`, `isPi0_iff_isSigma0_not`,
   `IsDelta0.compl`): `P ∈ Σ⁰_n ↔ ¬ P ∈ Π⁰_n`.
2. **Preimage / many-one closure** (`IsSigma0.comp_computable`, `IsPi0.comp_computable`,
   `IsDelta0.comp_computable`, `IsSigma0.of_manyOneReducible`).
3. **Monotonicity and level inclusions** (`IsSigma0.mono`, `IsPi0.mono`, `IsDelta0.mono`,
   `IsSigma0.to_isDelta0_succ`, `IsPi0.to_isDelta0_succ`).
4. **Quantifier contraction, Boolean closure, and bounded quantification**
   (`IsSigma0.exists_nat`, `IsPi0.forall_nat`, `IsSigma0.and`, `IsSigma0.or`,
   `IsPi0.and`, `IsPi0.or`, `IsSigma0.bounded_forall`, `IsPi0.bounded_exists`).
5. **Level-1 characterization** (`isSigma0_one_iff_rePred`, `isPi0_one_iff_coREPred`,
   `isDelta0_one_iff_computablePred`): `Σ⁰_1` coincides with `REPred` and `Δ⁰_1` coincides
   with `ComputablePred`.

## References

- S. C. Kleene, *Recursive predicates and quantifiers*, Trans. Amer. Math. Soc. 53 (1943), 41–73.
- H. Rogers, Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  Chapter 14.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 4.
-/

@[expose] public section

set_option autoImplicit false

open Encodable Denumerable

namespace TruthMines.Core.Computability.ArithmeticalHierarchy

/-! ### Core definitions -/

mutual

/-- `IsSigma0 n P` holds when `P : ℕ → Prop` lies in the level-`n` existential class `Σ⁰_n` of the
arithmetical hierarchy: `Σ⁰_0` consists of computable predicates (`ComputablePred`), and `Σ⁰_{n+1}`
consists of existential projections of `Π⁰_n` predicates along `Nat.pair`. -/
def IsSigma0 : ℕ → (ℕ → Prop) → Prop
  | 0, P => ComputablePred P
  | n + 1, P => ∃ Q : ℕ → Prop, IsPi0 n Q ∧ ∀ x, P x ↔ ∃ y, Q (Nat.pair x y)

/-- `IsPi0 n P` holds when `P : ℕ → Prop` lies in the level-`n` universal class `Π⁰_n` of the
arithmetical hierarchy: `Π⁰_0` consists of computable predicates (`ComputablePred`), and `Π⁰_{n+1}`
consists of universal projections of `Σ⁰_n` predicates along `Nat.pair`. -/
def IsPi0 : ℕ → (ℕ → Prop) → Prop
  | 0, P => ComputablePred P
  | n + 1, P => ∃ Q : ℕ → Prop, IsSigma0 n Q ∧ ∀ x, P x ↔ ∀ y, Q (Nat.pair x y)

end

/-- `IsDelta0 n P` holds when `P : ℕ → Prop` lies in `Δ⁰_n = Σ⁰_n ∩ Π⁰_n`. -/
def IsDelta0 (n : ℕ) (P : ℕ → Prop) : Prop :=
  IsSigma0 n P ∧ IsPi0 n P

theorem isSigma0_zero_iff {P : ℕ → Prop} : IsSigma0 0 P ↔ ComputablePred P := Iff.rfl

theorem isPi0_zero_iff {P : ℕ → Prop} : IsPi0 0 P ↔ ComputablePred P := Iff.rfl

theorem isDelta0_zero_iff {P : ℕ → Prop} : IsDelta0 0 P ↔ ComputablePred P :=
  ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

theorem isSigma0_succ_iff {n : ℕ} {P : ℕ → Prop} :
    IsSigma0 (n + 1) P ↔ ∃ Q : ℕ → Prop, IsPi0 n Q ∧ ∀ x, P x ↔ ∃ y, Q (Nat.pair x y) :=
  Iff.rfl

theorem isPi0_succ_iff {n : ℕ} {P : ℕ → Prop} :
    IsPi0 (n + 1) P ↔ ∃ Q : ℕ → Prop, IsSigma0 n Q ∧ ∀ x, P x ↔ ∀ y, Q (Nat.pair x y) :=
  Iff.rfl

theorem isDelta0_iff {n : ℕ} {P : ℕ → Prop} : IsDelta0 n P ↔ IsSigma0 n P ∧ IsPi0 n P :=
  Iff.rfl

/-! ### Extensionality -/

theorem IsSigma0.of_eq {n : ℕ} {P Q : ℕ → Prop} (hP : IsSigma0 n P) (h : ∀ x, P x ↔ Q x) :
    IsSigma0 n Q :=
  (funext fun x => propext (h x) : P = Q) ▸ hP

theorem IsPi0.of_eq {n : ℕ} {P Q : ℕ → Prop} (hP : IsPi0 n P) (h : ∀ x, P x ↔ Q x) :
    IsPi0 n Q :=
  (funext fun x => propext (h x) : P = Q) ▸ hP

theorem IsDelta0.of_eq {n : ℕ} {P Q : ℕ → Prop} (hP : IsDelta0 n P) (h : ∀ x, P x ↔ Q x) :
    IsDelta0 n Q :=
  ⟨hP.1.of_eq h, hP.2.of_eq h⟩

/-! ### Complement duality -/

private theorem isSigma0_and_isPi0_compl_duality :
    ∀ n : ℕ,
      (∀ P, IsSigma0 n P ↔ IsPi0 n (fun x => ¬ P x)) ∧
      (∀ P, IsPi0 n P ↔ IsSigma0 n (fun x => ¬ P x))
  | 0 =>
    ⟨fun P => ⟨ComputablePred.not, fun h => (ComputablePred.not h).of_eq fun _ => not_not⟩,
     fun P => ⟨ComputablePred.not, fun h => (ComputablePred.not h).of_eq fun _ => not_not⟩⟩
  | n + 1 => by
    obtain ⟨ihS, ihP⟩ := isSigma0_and_isPi0_compl_duality n
    constructor
    · intro P
      constructor
      · rintro ⟨Q, hQ, hPQ⟩
        refine ⟨fun z => ¬ Q z, (ihP Q).1 hQ, fun x => ?_⟩
        dsimp only
        rw [hPQ x, not_exists]
      · rintro ⟨Q, hQ, hPQ⟩
        refine ⟨fun z => ¬ Q z, (ihS Q).1 hQ, fun x => ?_⟩
        have hnot : ¬ P x ↔ ∀ y, Q (Nat.pair x y) := hPQ x
        calc
          P x ↔ ¬ ¬ P x := not_not.symm
          _ ↔ ¬ ∀ y, Q (Nat.pair x y) := not_congr hnot
          _ ↔ ∃ y, ¬ Q (Nat.pair x y) := not_forall
    · intro P
      constructor
      · rintro ⟨Q, hQ, hPQ⟩
        refine ⟨fun z => ¬ Q z, (ihS Q).1 hQ, fun x => ?_⟩
        dsimp only
        rw [hPQ x, not_forall]
      · rintro ⟨Q, hQ, hPQ⟩
        refine ⟨fun z => ¬ Q z, (ihP Q).1 hQ, fun x => ?_⟩
        have hnot : ¬ P x ↔ ∃ y, Q (Nat.pair x y) := hPQ x
        calc
          P x ↔ ¬ ¬ P x := not_not.symm
          _ ↔ ¬ ∃ y, Q (Nat.pair x y) := not_congr hnot
          _ ↔ ∀ y, ¬ Q (Nat.pair x y) := not_exists

theorem isSigma0_iff_isPi0_not {n : ℕ} {P : ℕ → Prop} :
    IsSigma0 n P ↔ IsPi0 n (fun x => ¬ P x) :=
  (isSigma0_and_isPi0_compl_duality n).1 P

theorem isPi0_iff_isSigma0_not {n : ℕ} {P : ℕ → Prop} :
    IsPi0 n P ↔ IsSigma0 n (fun x => ¬ P x) :=
  (isSigma0_and_isPi0_compl_duality n).2 P

theorem IsSigma0.not {n : ℕ} {P : ℕ → Prop} (h : IsSigma0 n P) :
    IsPi0 n (fun x => ¬ P x) :=
  isSigma0_iff_isPi0_not.1 h

theorem IsPi0.not {n : ℕ} {P : ℕ → Prop} (h : IsPi0 n P) :
    IsSigma0 n (fun x => ¬ P x) :=
  isPi0_iff_isSigma0_not.1 h

theorem IsDelta0.not {n : ℕ} {P : ℕ → Prop} (h : IsDelta0 n P) :
    IsDelta0 n (fun x => ¬ P x) :=
  ⟨h.2.not, h.1.not⟩

theorem isSigma0_iff_isPi0_compl {n : ℕ} {A : Set ℕ} :
    IsSigma0 n A ↔ IsPi0 n Aᶜ :=
  isSigma0_iff_isPi0_not

theorem isPi0_iff_isSigma0_compl {n : ℕ} {A : Set ℕ} :
    IsPi0 n A ↔ IsSigma0 n Aᶜ :=
  isPi0_iff_isSigma0_not

theorem IsDelta0.compl {n : ℕ} {A : Set ℕ} (h : IsDelta0 n A) : IsDelta0 n Aᶜ :=
  h.not

/-! ### Closure under computable preimages and many-one reductions -/

private theorem comp_computable_aux :
    ∀ n : ℕ,
      (∀ {Q : ℕ → Prop} {f : ℕ → ℕ}, IsSigma0 n Q → Computable f → IsSigma0 n (fun x => Q (f x))) ∧
      (∀ {Q : ℕ → Prop} {f : ℕ → ℕ}, IsPi0 n Q → Computable f → IsPi0 n (fun x => Q (f x)))
  | 0 =>
    let h0 : ∀ {Q : ℕ → Prop} {f : ℕ → ℕ}, ComputablePred Q → Computable f →
        ComputablePred (fun x => Q (f x)) := fun {Q _} hQ hf =>
      ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk Q hf) hQ
    ⟨h0, h0⟩
  | n + 1 => by
    obtain ⟨ihS, ihP⟩ := comp_computable_aux n
    constructor
    · intro Q f hQ hf
      rcases hQ with ⟨R, hR, hQR⟩
      let g : ℕ → ℕ := fun p => Nat.pair (f p.unpair.1) p.unpair.2
      have hg : Computable g :=
        Primrec₂.natPair.to_comp.comp
          (hf.comp (Primrec.fst.to_comp.comp Primrec.unpair.to_comp))
          (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
      refine ⟨fun p => R (g p), ihP hR hg, fun x => ?_⟩
      simpa [g] using hQR (f x)
    · intro Q f hQ hf
      rcases hQ with ⟨R, hR, hQR⟩
      let g : ℕ → ℕ := fun p => Nat.pair (f p.unpair.1) p.unpair.2
      have hg : Computable g :=
        Primrec₂.natPair.to_comp.comp
          (hf.comp (Primrec.fst.to_comp.comp Primrec.unpair.to_comp))
          (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
      refine ⟨fun p => R (g p), ihS hR hg, fun x => ?_⟩
      simpa [g] using hQR (f x)

theorem IsSigma0.comp_computable {n : ℕ} {Q : ℕ → Prop} {f : ℕ → ℕ}
    (hQ : IsSigma0 n Q) (hf : Computable f) : IsSigma0 n (fun x => Q (f x)) :=
  (comp_computable_aux n).1 hQ hf

theorem IsPi0.comp_computable {n : ℕ} {Q : ℕ → Prop} {f : ℕ → ℕ}
    (hQ : IsPi0 n Q) (hf : Computable f) : IsPi0 n (fun x => Q (f x)) :=
  (comp_computable_aux n).2 hQ hf

theorem IsDelta0.comp_computable {n : ℕ} {Q : ℕ → Prop} {f : ℕ → ℕ}
    (hQ : IsDelta0 n Q) (hf : Computable f) : IsDelta0 n (fun x => Q (f x)) :=
  ⟨hQ.1.comp_computable hf, hQ.2.comp_computable hf⟩

theorem IsSigma0.of_manyOneReducible {n : ℕ} {P Q : ℕ → Prop}
    (hm : P ≤₀ Q) (hQ : IsSigma0 n Q) : IsSigma0 n P := by
  rcases hm with ⟨f, hf, hiff⟩
  exact (hQ.comp_computable hf).of_eq fun x => (hiff x).symm

theorem IsPi0.of_manyOneReducible {n : ℕ} {P Q : ℕ → Prop}
    (hm : P ≤₀ Q) (hQ : IsPi0 n Q) : IsPi0 n P := by
  rcases hm with ⟨f, hf, hiff⟩
  exact (hQ.comp_computable hf).of_eq fun x => (hiff x).symm

theorem IsDelta0.of_manyOneReducible {n : ℕ} {P Q : ℕ → Prop}
    (hm : P ≤₀ Q) (hQ : IsDelta0 n Q) : IsDelta0 n P :=
  ⟨hQ.1.of_manyOneReducible hm, hQ.2.of_manyOneReducible hm⟩

/-! ### Monotonicity and level inclusions -/

theorem IsPi0.to_isSigma0_succ {n : ℕ} {P : ℕ → Prop} (hP : IsPi0 n P) :
    IsSigma0 (n + 1) P := by
  refine ⟨fun p => P p.unpair.1,
    hP.comp_computable (Primrec.fst.to_comp.comp Primrec.unpair.to_comp), fun x => ?_⟩
  simp

theorem IsSigma0.to_isPi0_succ {n : ℕ} {P : ℕ → Prop} (hP : IsSigma0 n P) :
    IsPi0 (n + 1) P := by
  refine ⟨fun p => P p.unpair.1,
    hP.comp_computable (Primrec.fst.to_comp.comp Primrec.unpair.to_comp), fun x => ?_⟩
  simp

private theorem mono_succ_aux :
    ∀ n : ℕ,
      (∀ {P : ℕ → Prop}, IsSigma0 n P → IsSigma0 (n + 1) P) ∧
      (∀ {P : ℕ → Prop}, IsPi0 n P → IsPi0 (n + 1) P)
  | 0 => ⟨fun hP => IsPi0.to_isSigma0_succ hP, fun hP => IsSigma0.to_isPi0_succ hP⟩
  | n + 1 => by
    obtain ⟨ihS, ihP⟩ := mono_succ_aux n
    exact ⟨fun ⟨Q, hQ, hPQ⟩ => ⟨Q, ihP hQ, hPQ⟩, fun ⟨Q, hQ, hPQ⟩ => ⟨Q, ihS hQ, hPQ⟩⟩

theorem IsSigma0.mono_succ {n : ℕ} {P : ℕ → Prop} (hP : IsSigma0 n P) : IsSigma0 (n + 1) P :=
  (mono_succ_aux n).1 hP

theorem IsPi0.mono_succ {n : ℕ} {P : ℕ → Prop} (hP : IsPi0 n P) : IsPi0 (n + 1) P :=
  (mono_succ_aux n).2 hP

theorem IsSigma0.to_isDelta0_succ {n : ℕ} {P : ℕ → Prop} (hP : IsSigma0 n P) :
    IsDelta0 (n + 1) P :=
  ⟨hP.mono_succ, hP.to_isPi0_succ⟩

theorem IsPi0.to_isDelta0_succ {n : ℕ} {P : ℕ → Prop} (hP : IsPi0 n P) :
    IsDelta0 (n + 1) P :=
  ⟨hP.to_isSigma0_succ, hP.mono_succ⟩

theorem IsSigma0.mono {m n : ℕ} {P : ℕ → Prop} (hmn : m ≤ n) (hP : IsSigma0 m P) :
    IsSigma0 n P := by
  induction hmn with
  | refl => exact hP
  | step _ ih => exact ih.mono_succ

theorem IsPi0.mono {m n : ℕ} {P : ℕ → Prop} (hmn : m ≤ n) (hP : IsPi0 m P) :
    IsPi0 n P := by
  induction hmn with
  | refl => exact hP
  | step _ ih => exact ih.mono_succ

theorem IsDelta0.mono {m n : ℕ} {P : ℕ → Prop} (hmn : m ≤ n) (hP : IsDelta0 m P) :
    IsDelta0 n P :=
  ⟨hP.1.mono hmn, hP.2.mono hmn⟩

theorem IsSigma0.of_computable {n : ℕ} {P : ℕ → Prop} (hP : ComputablePred P) :
    IsSigma0 n P :=
  IsSigma0.mono (Nat.zero_le n) hP

theorem IsPi0.of_computable {n : ℕ} {P : ℕ → Prop} (hP : ComputablePred P) :
    IsPi0 n P :=
  IsPi0.mono (Nat.zero_le n) hP

theorem IsDelta0.of_computable {n : ℕ} {P : ℕ → Prop} (hP : ComputablePred P) :
    IsDelta0 n P :=
  ⟨IsSigma0.of_computable hP, IsPi0.of_computable hP⟩

/-! ### Quantifier contraction -/

theorem IsSigma0.exists_nat {n : ℕ} {P : ℕ → Prop} (hP : IsSigma0 (n + 1) P) :
    IsSigma0 (n + 1) (fun x => ∃ y, P (Nat.pair x y)) := by
  rcases hP with ⟨Q, hQ, hPQ⟩
  let g : ℕ → ℕ := fun p => Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1) p.unpair.2.unpair.2
  have hg : Computable g :=
    Primrec₂.natPair.to_comp.comp
      (Primrec₂.natPair.to_comp.comp
        (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
        (Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
          Primrec.snd.to_comp.comp Primrec.unpair.to_comp))
      (Primrec.snd.to_comp.comp <| Primrec.unpair.to_comp.comp <|
        Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
  refine ⟨fun p => Q (g p), hQ.comp_computable hg, fun x => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    rcases (hPQ (Nat.pair x y)).1 hy with ⟨z, hz⟩
    exact ⟨Nat.pair y z, by simpa [g] using hz⟩
  · rintro ⟨w, hw⟩
    refine ⟨w.unpair.1, (hPQ _).2 ⟨w.unpair.2, ?_⟩⟩
    simpa [g] using hw

theorem IsPi0.forall_nat {n : ℕ} {P : ℕ → Prop} (hP : IsPi0 (n + 1) P) :
    IsPi0 (n + 1) (fun x => ∀ y, P (Nat.pair x y)) := by
  have hS : IsSigma0 (n + 1) (fun x => ∃ y, ¬ P (Nat.pair x y)) :=
    (hP.not).exists_nat
  exact (hS.not).of_eq fun x => not_exists_not

/-! ### Boolean closure (conjunction and disjunction) -/

private theorem computablePred_and {P Q : ℕ → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred (fun x => P x ∧ Q x) := by
  obtain ⟨f, hf, hPf⟩ := ComputablePred.computable_iff.1 hP
  obtain ⟨g, hg, hQg⟩ := ComputablePred.computable_iff.1 hQ
  refine ComputablePred.computable_iff.2 ⟨fun x => f x && g x, ?_, ?_⟩
  · exact (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to_comp.comp
      (hf.pair hg) |>.of_eq fun x => by cases f x <;> simp
  · funext x
    have hp : P x ↔ f x = true := by rw [hPf]
    have hq : Q x ↔ g x = true := by rw [hQg]
    exact propext (by simp [hp, hq])

private theorem computablePred_or {P Q : ℕ → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred (fun x => P x ∨ Q x) :=
  (computablePred_and hP.not hQ.not).not.of_eq fun _ => by tauto

private theorem isSigma0_and_isPi0_bool_closure :
    ∀ n : ℕ,
      (∀ {P Q}, IsSigma0 n P → IsSigma0 n Q → IsSigma0 n (fun x => P x ∧ Q x)) ∧
      (∀ {P Q}, IsSigma0 n P → IsSigma0 n Q → IsSigma0 n (fun x => P x ∨ Q x)) ∧
      (∀ {P Q}, IsPi0 n P → IsPi0 n Q → IsPi0 n (fun x => P x ∧ Q x)) ∧
      (∀ {P Q}, IsPi0 n P → IsPi0 n Q → IsPi0 n (fun x => P x ∨ Q x))
  | 0 =>
    ⟨fun hP hQ => computablePred_and hP hQ,
     fun hP hQ => computablePred_or hP hQ,
     fun hP hQ => computablePred_and hP hQ,
     fun hP hQ => computablePred_or hP hQ⟩
  | n + 1 => by
    obtain ⟨ihSAnd, ihSOr, ihPAnd, ihPOr⟩ := isSigma0_and_isPi0_bool_closure n
    have hSAnd : ∀ {P Q}, IsSigma0 (n + 1) P → IsSigma0 (n + 1) Q →
        IsSigma0 (n + 1) (fun x => P x ∧ Q x) := by
      rintro P Q ⟨R₁, hR₁, hPR₁⟩ ⟨R₂, hR₂, hQR₂⟩
      let g₁ : ℕ → ℕ := fun p => Nat.pair p.unpair.1 p.unpair.2.unpair.1
      let g₂ : ℕ → ℕ := fun p => Nat.pair p.unpair.1 p.unpair.2.unpair.2
      have hg₁ : Computable g₁ :=
        Primrec₂.natPair.to_comp.comp
          (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
          (Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
            Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
      have hg₂ : Computable g₂ :=
        Primrec₂.natPair.to_comp.comp
          (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
          (Primrec.snd.to_comp.comp <| Primrec.unpair.to_comp.comp <|
            Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
      refine ⟨fun p => R₁ (g₁ p) ∧ R₂ (g₂ p),
        ihPAnd (hR₁.comp_computable hg₁) (hR₂.comp_computable hg₂), fun x => ?_⟩
      constructor
      · rintro ⟨hPx, hQx⟩
        rcases (hPR₁ x).1 hPx with ⟨y₁, hy₁⟩
        rcases (hQR₂ x).1 hQx with ⟨y₂, hy₂⟩
        exact ⟨Nat.pair y₁ y₂, by simpa [g₁, g₂] using And.intro hy₁ hy₂⟩
      · rintro ⟨w, h₁, h₂⟩
        exact ⟨(hPR₁ x).2 ⟨w.unpair.1, by simpa [g₁] using h₁⟩,
               (hQR₂ x).2 ⟨w.unpair.2, by simpa [g₂] using h₂⟩⟩
    have hSOr : ∀ {P Q}, IsSigma0 (n + 1) P → IsSigma0 (n + 1) Q →
        IsSigma0 (n + 1) (fun x => P x ∨ Q x) := by
      rintro P Q ⟨R₁, hR₁, hPR₁⟩ ⟨R₂, hR₂, hQR₂⟩
      refine ⟨fun p => R₁ p ∨ R₂ p, ihPOr hR₁ hR₂, fun x => ?_⟩
      dsimp only
      rw [hPR₁ x, hQR₂ x, exists_or]
    have hPAnd : ∀ {P Q}, IsPi0 (n + 1) P → IsPi0 (n + 1) Q →
        IsPi0 (n + 1) (fun x => P x ∧ Q x) := fun hP hQ =>
      (hSOr hP.not hQ.not).not.of_eq fun _ => by tauto
    have hPOr : ∀ {P Q}, IsPi0 (n + 1) P → IsPi0 (n + 1) Q →
        IsPi0 (n + 1) (fun x => P x ∨ Q x) := fun hP hQ =>
      (hSAnd hP.not hQ.not).not.of_eq fun _ => by tauto
    exact ⟨hSAnd, hSOr, hPAnd, hPOr⟩

theorem IsSigma0.and {n : ℕ} {P Q : ℕ → Prop} (hP : IsSigma0 n P) (hQ : IsSigma0 n Q) :
    IsSigma0 n (fun x => P x ∧ Q x) :=
  (isSigma0_and_isPi0_bool_closure n).1 hP hQ

theorem IsSigma0.or {n : ℕ} {P Q : ℕ → Prop} (hP : IsSigma0 n P) (hQ : IsSigma0 n Q) :
    IsSigma0 n (fun x => P x ∨ Q x) :=
  (isSigma0_and_isPi0_bool_closure n).2.1 hP hQ

theorem IsPi0.and {n : ℕ} {P Q : ℕ → Prop} (hP : IsPi0 n P) (hQ : IsPi0 n Q) :
    IsPi0 n (fun x => P x ∧ Q x) :=
  (isSigma0_and_isPi0_bool_closure n).2.2.1 hP hQ

theorem IsPi0.or {n : ℕ} {P Q : ℕ → Prop} (hP : IsPi0 n P) (hQ : IsPi0 n Q) :
    IsPi0 n (fun x => P x ∨ Q x) :=
  (isSigma0_and_isPi0_bool_closure n).2.2.2 hP hQ

theorem IsDelta0.and {n : ℕ} {P Q : ℕ → Prop} (hP : IsDelta0 n P) (hQ : IsDelta0 n Q) :
    IsDelta0 n (fun x => P x ∧ Q x) :=
  ⟨hP.1.and hQ.1, hP.2.and hQ.2⟩

theorem IsDelta0.or {n : ℕ} {P Q : ℕ → Prop} (hP : IsDelta0 n P) (hQ : IsDelta0 n Q) :
    IsDelta0 n (fun x => P x ∨ Q x) :=
  ⟨hP.1.or hQ.1, hP.2.or hQ.2⟩

/-! ### Bounded quantification -/

/-- Extract the `q`-th entry of a `Primcodable`-encoded `List ℕ` (defaulting to `0`). -/
private def seqGet (s q : ℕ) : ℕ :=
  (((Encodable.decode (α := List ℕ) s).getD [])[q]?).getD 0

private theorem primrec₂_seqGet : Primrec₂ seqGet := by
  have hdec : Primrec (Encodable.decode (α := List ℕ)) :=
    Primrec.encode_iff.1 (Primrec.nat_iff.2 (Primcodable.prim (List ℕ)))
  have hlist : Primrec (fun s : ℕ => (Encodable.decode (α := List ℕ) s).getD []) :=
    Primrec.option_getD.comp hdec (Primrec.const [])
  have hget : Primrec (fun p : ℕ × ℕ => ((Encodable.decode (α := List ℕ) p.1).getD [])[p.2]?) :=
    Primrec.list_getElem?.comp (hlist.comp Primrec.fst) Primrec.snd
  exact Primrec₂.mk <| Primrec.option_getD.comp hget (Primrec.const 0)

private theorem seqGet_encode_map (f : ℕ → ℕ) {k q : ℕ} (hq : q < k) :
    seqGet (encode ((List.range k).map f)) q = f q := by
  simp [seqGet, hq]

private theorem computablePred_bounded_forall {P : ℕ → Prop} (hP : ComputablePred P) :
    ComputablePred (fun p : ℕ => ∀ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) := by
  obtain ⟨f, hf, hPf⟩ := ComputablePred.computable_iff.1 hP
  let g : ℕ → ℕ → Bool := fun x k =>
    Nat.rec true (fun q acc => acc && f (Nat.pair x q)) k
  have hg : Computable (fun p : ℕ => g p.unpair.1 p.unpair.2) := by
    have hstep : Computable₂ (fun (p : ℕ) (r : ℕ × Bool) =>
        r.2 && f (Nat.pair p.unpair.1 r.1)) :=
      Computable₂.mk <|
        (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to_comp.comp
          ((Computable.snd.comp Computable.snd).pair
            (hf.comp (Primrec₂.natPair.to_comp.comp
              (Computable.fst.comp <| Primrec.unpair.to_comp.comp Computable.fst)
              (Computable.fst.comp Computable.snd)))) |>.of_eq fun q => by
          cases q.2.2 <;> simp
    exact (Computable.nat_rec (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
      (Computable.const true) hstep).of_eq fun _ => rfl
  refine ComputablePred.computable_iff.2 ⟨fun p => g p.unpair.1 p.unpair.2, hg, ?_⟩
  funext p
  apply propext
  suffices ∀ x k, (∀ q < k, P (Nat.pair x q)) ↔ g x k = true by
    simpa using this p.unpair.1 p.unpair.2
  intro x k
  induction k with
  | zero => simp [g]
  | succ k ih =>
    have hPk : P (Nat.pair x k) ↔ f (Nat.pair x k) = true := by rw [hPf]
    simp only [g, Bool.and_eq_true]
    rw [← ih, ← hPk]
    constructor
    · intro h
      exact ⟨fun q hq => h q (Nat.lt_succ_of_lt hq), h k (Nat.lt_succ_self k)⟩
    · rintro ⟨h1, h2⟩ q hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · exact h1 q hlt
      · exact h2

private theorem bounded_forall_aux :
    ∀ n : ℕ,
      (∀ {P : ℕ → Prop}, IsSigma0 n P →
        IsSigma0 n (fun p => ∀ q < p.unpair.2, P (Nat.pair p.unpair.1 q))) ∧
      (∀ {P : ℕ → Prop}, IsPi0 n P →
        IsPi0 n (fun p => ∀ q < p.unpair.2, P (Nat.pair p.unpair.1 q)))
  | 0 => ⟨computablePred_bounded_forall, computablePred_bounded_forall⟩
  | n + 1 => by
    obtain ⟨_, ihP⟩ := bounded_forall_aux n
    have hPi : ∀ {P : ℕ → Prop}, IsPi0 (n + 1) P →
        IsPi0 (n + 1) (fun p => ∀ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) := by
      rintro P ⟨Q, hQ, hPQ⟩
      let hlt : ComputablePred (fun r : ℕ => ¬ (r.unpair.2.unpair.1 < r.unpair.1.unpair.2)) :=
        (PrimrecPred.not (Primrec.nat_lt.comp
          (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))).computablePred
      let arg : ℕ → ℕ := fun r =>
        Nat.pair (Nat.pair r.unpair.1.unpair.1 r.unpair.2.unpair.1) r.unpair.2.unpair.2
      have harg : Computable arg :=
        Primrec₂.natPair.to_comp.comp
          (Primrec₂.natPair.to_comp.comp
            (Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
              Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
            (Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
              Primrec.snd.to_comp.comp Primrec.unpair.to_comp))
          (Primrec.snd.to_comp.comp <| Primrec.unpair.to_comp.comp <|
            Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
      refine ⟨fun r => ¬ (r.unpair.2.unpair.1 < r.unpair.1.unpair.2) ∨ Q (arg r),
        (IsSigma0.of_computable hlt).or (hQ.comp_computable harg), fun p => ?_⟩
      constructor
      · intro h w
        by_cases hq : w.unpair.1 < p.unpair.2
        · right
          simpa [arg] using ((hPQ _).1 (h w.unpair.1 hq)) w.unpair.2
        · left; simpa using hq
      · intro h q hq
        refine (hPQ _).2 fun y => ?_
        have hw := h (Nat.pair q y)
        simp only [Nat.unpair_pair, arg] at hw
        exact hw.resolve_left (not_not.2 hq)
    have hSigma : ∀ {P : ℕ → Prop}, IsSigma0 (n + 1) P →
        IsSigma0 (n + 1) (fun p => ∀ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) := by
      rintro P ⟨Q, hQ, hPQ⟩
      let arg : ℕ → ℕ := fun r =>
        Nat.pair (Nat.pair r.unpair.1.unpair.1.unpair.1 r.unpair.2)
          (seqGet r.unpair.1.unpair.2 r.unpair.2)
      have harg : Computable arg :=
        Primrec₂.natPair.to_comp.comp
          (Primrec₂.natPair.to_comp.comp
            (Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
              Primrec.fst.to_comp.comp <| Primrec.unpair.to_comp.comp <|
              Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
            (Primrec.snd.to_comp.comp Primrec.unpair.to_comp))
          (primrec₂_seqGet.to_comp.comp
            (Primrec.snd.to_comp.comp <| Primrec.unpair.to_comp.comp <|
              Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
            (Primrec.snd.to_comp.comp Primrec.unpair.to_comp))
      have hinner : IsPi0 n (fun u => ∀ q < u.unpair.2,
          Q (Nat.pair (Nat.pair u.unpair.1.unpair.1.unpair.1 q)
            (seqGet u.unpair.1.unpair.2 q))) := by
        simpa [arg] using ihP (hQ.comp_computable harg)
      let wrap : ℕ → ℕ := fun ps => Nat.pair ps ps.unpair.1.unpair.2
      have hwrap : Computable wrap :=
        Primrec₂.natPair.to_comp.comp Computable.id
          (Primrec.snd.to_comp.comp <| Primrec.unpair.to_comp.comp <|
            Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
      refine ⟨fun ps => ∀ q < ps.unpair.1.unpair.2,
          Q (Nat.pair (Nat.pair ps.unpair.1.unpair.1 q) (seqGet ps.unpair.2 q)),
        (hinner.comp_computable hwrap).of_eq (fun ps => by simp [wrap]), fun p => ?_⟩
      constructor
      · intro h
        have hch : ∀ q, ∃ y, q < p.unpair.2 → Q (Nat.pair (Nat.pair p.unpair.1 q) y) := fun q => by
          by_cases hq : q < p.unpair.2
          · obtain ⟨y, hy⟩ := (hPQ _).1 (h q hq)
            exact ⟨y, fun _ => hy⟩
          · exact ⟨0, fun h' => absurd h' hq⟩
        choose f hf using hch
        refine ⟨encode ((List.range p.unpair.2).map f), fun q hq => ?_⟩
        simp only [Nat.unpair_pair] at hq ⊢
        rw [seqGet_encode_map f hq]
        exact hf q hq
      · rintro ⟨s, hs⟩ q hq
        simp only [Nat.unpair_pair] at hs
        exact (hPQ _).2 ⟨seqGet s q, hs q hq⟩
    exact ⟨hSigma, hPi⟩

theorem IsSigma0.bounded_forall {n : ℕ} {P : ℕ → Prop} (hP : IsSigma0 n P) :
    IsSigma0 n (fun p => ∀ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) :=
  (bounded_forall_aux n).1 hP

theorem IsPi0.bounded_forall {n : ℕ} {P : ℕ → Prop} (hP : IsPi0 n P) :
    IsPi0 n (fun p => ∀ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) :=
  (bounded_forall_aux n).2 hP

theorem IsSigma0.bounded_exists {n : ℕ} {P : ℕ → Prop} (hP : IsSigma0 n P) :
    IsSigma0 n (fun p => ∃ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) :=
  (hP.not.bounded_forall.not).of_eq fun _ => by simp

theorem IsPi0.bounded_exists {n : ℕ} {P : ℕ → Prop} (hP : IsPi0 n P) :
    IsPi0 n (fun p => ∃ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) :=
  (hP.not.bounded_forall.not).of_eq fun _ => by simp

theorem IsDelta0.bounded_forall {n : ℕ} {P : ℕ → Prop} (hP : IsDelta0 n P) :
    IsDelta0 n (fun p => ∀ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) :=
  ⟨hP.1.bounded_forall, hP.2.bounded_forall⟩

theorem IsDelta0.bounded_exists {n : ℕ} {P : ℕ → Prop} (hP : IsDelta0 n P) :
    IsDelta0 n (fun p => ∃ q < p.unpair.2, P (Nat.pair p.unpair.1 q)) :=
  ⟨hP.1.bounded_exists, hP.2.bounded_exists⟩

/-- Convenience form of bounded universal quantification with a computable bound `b : ℕ → ℕ`. -/
theorem IsSigma0.bounded_forall_comp {n : ℕ} {P : ℕ → Prop} {b : ℕ → ℕ}
    (hP : IsSigma0 n P) (hb : Computable b) :
    IsSigma0 n (fun x => ∀ q < b x, P (Nat.pair x q)) := by
  have hcomp : Computable (fun x => Nat.pair x (b x)) :=
    Primrec₂.natPair.to_comp.comp Computable.id hb
  exact (hP.bounded_forall.comp_computable hcomp).of_eq fun x => by simp

/-- Convenience form of bounded universal quantification for `Π⁰_n` with a computable bound. -/
theorem IsPi0.bounded_forall_comp {n : ℕ} {P : ℕ → Prop} {b : ℕ → ℕ}
    (hP : IsPi0 n P) (hb : Computable b) :
    IsPi0 n (fun x => ∀ q < b x, P (Nat.pair x q)) := by
  have hcomp : Computable (fun x => Nat.pair x (b x)) :=
    Primrec₂.natPair.to_comp.comp Computable.id hb
  exact (hP.bounded_forall.comp_computable hcomp).of_eq fun x => by simp

/-! ### Level-1 characterizations (`Σ⁰_1 = REPred`, `Δ⁰_1 = ComputablePred`) -/

/-- A predicate `P : ℕ → Prop` is `Σ⁰_1` if and only if it is recursively enumerable (`REPred`). -/
theorem isSigma0_one_iff_rePred {P : ℕ → Prop} : IsSigma0 1 P ↔ REPred P := by
  constructor
  · rintro ⟨Q, hQ, hPQ⟩
    obtain ⟨f, hf, hQf⟩ := ComputablePred.computable_iff.1 hQ
    let p : ℕ → ℕ →. Bool := fun x y => Part.some (f (Nat.pair x y))
    have hrf : Partrec (fun x : ℕ => Nat.rfind (p x)) :=
      Partrec.rfind (hf.comp (Primrec₂.natPair.to_comp.comp Computable.fst Computable.snd)).partrec
    refine hrf.dom_re.of_eq fun x => ?_
    rw [hPQ x, Nat.rfind_dom]
    constructor
    · rintro ⟨y, hy, _⟩
      exact ⟨y, by rw [hQf]; simpa [p] using hy⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_, fun {_} _ => trivial⟩
      rw [hQf] at hy
      simpa [p] using hy
  · intro hRE
    let f : ℕ →. ℕ := fun x => Part.assert (P x) fun _ => Part.some 0
    have hf : Nat.Partrec f :=
      Partrec.nat_iff.1 <|
        (hRE.map (Computable.const (0 : ℕ)).to₂).of_eq fun x => by
          ext v; simp [f, Part.mem_map_iff, eq_comm]
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hf
    have hQ : PrimrecPred (fun p : ℕ => (c.evaln p.unpair.2 p.unpair.1).isSome = true) := by
      have hev : Primrec (fun p : ℕ => (c.evaln p.unpair.2 p.unpair.1).isSome) :=
        Primrec.option_isSome.comp <|
          Nat.Partrec.Code.primrec_evaln.comp
            (((Primrec.snd.comp Primrec.unpair).pair (Primrec.const c)).pair
              (Primrec.fst.comp Primrec.unpair))
      exact Primrec.eq.comp hev (Primrec.const true)
    refine ⟨fun p => (c.evaln p.unpair.2 p.unpair.1).isSome = true, hQ.computablePred, fun x => ?_⟩
    have hdom : P x ↔ (c.eval x).Dom := by
      rw [hc, Part.dom_iff_mem]
      simp [f]
    rw [hdom, Part.dom_iff_mem]
    simp only [Nat.unpair_pair, Option.isSome_iff_exists]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hv
      exact ⟨k, v, hk⟩
    · rintro ⟨k, v, hk⟩
      exact ⟨v, Nat.Partrec.Code.evaln_sound hk⟩

/-- A predicate `P : ℕ → Prop` is `Π⁰_1` if and only if its complement is recursively enumerable. -/
theorem isPi0_one_iff_coREPred {P : ℕ → Prop} :
    IsPi0 1 P ↔ REPred (fun x => ¬ P x) :=
  isPi0_iff_isSigma0_not.trans isSigma0_one_iff_rePred

/-- A predicate `P : ℕ → Prop` is `Δ⁰_1` if and only if it is computable (`ComputablePred`). -/
theorem isDelta0_one_iff_computablePred {P : ℕ → Prop} :
    IsDelta0 1 P ↔ ComputablePred P := by
  rw [IsDelta0, isSigma0_one_iff_rePred, isPi0_one_iff_coREPred,
    ComputablePred.computable_iff_re_compl_re']

end TruthMines.Core.Computability.ArithmeticalHierarchy
