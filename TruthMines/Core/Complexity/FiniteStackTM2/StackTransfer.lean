module

public import TruthMines.Core.Complexity.FiniteStackTM2.Simulation

/-! # Finite TM2 stack transfer, fixed-list push and duplicated transfer

This is the original machine construction used by the gate compiler, on Mathlib's
`Turing.FinTM2` and `Turing.TM2ComputableInPolyTime`. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2

open scoped BigOperators
open Turing StateTransition

/-- Generic 1-pass stack-pop-and-mapped-push loop statement transferring `k_src` onto `k_dst`
in reverse order using an `Option (Γ k_dst)` scratch slot in `σ`. -/
def revTransferStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src k_dst : K) (mapFn : Γ k_src → Γ k_dst) (dflt : Γ k_dst)
    (getOpt : σ → Option (Γ k_dst)) (setOpt : σ → Option (Γ k_dst) → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v (x.map mapFn))
    (.branch (fun v => (getOpt v).isSome)
      (.push k_dst (fun v => (getOpt v).getD dflt)
        (.load (fun v => setOpt v none) (.goto fun _ => lbl)))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma revTransfer_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ)
    (k_src k_dst : K) (hne : k_src ≠ k_dst)
    (mapFn : Γ k_src → Γ k_dst) (dflt : Γ k_dst)
    (getOpt : σ → Option (Γ k_dst)) (setOpt : σ → Option (Γ k_dst) → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = revTransferStmt k_src k_dst mapFn dflt getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v,
          Function.update (Function.update S k_src []) k_dst
            ((xs.map mapFn).reverse ++ S k_dst)⟩
  | [], v, S, hv0, hS => by
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, revTransferStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        Option.map_none, List.tail_nil, hget_set, Option.isSome_none, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
      congr 2
      funext k
      by_cases hkd : k = k_dst
      · subst hkd
        have hne' : k ≠ k_src := hne.symm
        simp [Function.update, hne']
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · simp [Function.update, hkd, hks]
  | x :: rest, v, S, hv0, hS => by
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega]
      rw [Function.iterate_succ_apply, flip_bind_some]
      simp only [Turing.TM2.step, hM, revTransferStmt, Turing.TM2.stepAux, hS,
        List.head?_cons, Option.map_some, List.tail_cons, hget_set, Option.isSome_some,
        cond, Option.getD_some, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      have hdst_unch : Function.update S k_src rest k_dst = S k_dst :=
        Function.update_of_ne hne.symm ..
      rw [hv_eq, hdst_unch]
      let S' := Function.update (Function.update S k_src rest) k_dst (mapFn x :: S k_dst)
      have hS'_src : S' k_src = rest := by
        dsimp [S']; rw [Function.update_of_ne hne, Function.update_self]
      have hS'_dst : S' k_dst = mapFn x :: S k_dst := Function.update_self ..
      change (flip bind (Turing.TM2.step M))^[rest.length + 1] (some ⟨some lbl, v, S'⟩) = _
      rw [revTransfer_evals M k_src k_dst hne mapFn dflt getOpt setOpt
        hget_set hset_set hset_get lbl nextLbl hM rest v S' hv0 hS'_src]
      congr 2
      funext k
      by_cases hkd : k = k_dst
      · subst hkd
        simp only [Function.update_self, hS'_dst, List.map_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]
      · by_cases hks : k = k_src
        · subst hks; simp [Function.update, hkd]
        · simp [S', Function.update, hkd, hks]

/-- Single-step statement pushing a fixed list `cs` onto `k_dst` (in reverse order of `cs`). -/
def pushConstStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_dst : K) : List (Γ k_dst) → Λ → Turing.TM2.Stmt Γ Λ σ
  | [], nextLbl => .goto fun _ => nextLbl
  | c :: cs, nextLbl => .push k_dst (fun _ => c) (pushConstStmt k_dst cs nextLbl)

lemma stepAux_pushConstStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k_dst : K) (cs : List (Γ k_dst)) (nextLbl : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (pushConstStmt k_dst cs nextLbl) v S =
      ⟨some nextLbl, v, Function.update S k_dst (cs.reverse ++ S k_dst)⟩ := by
  induction cs generalizing S with
  | nil =>
      simp only [pushConstStmt, Turing.TM2.stepAux, List.reverse_nil, List.nil_append]
      congr 1; funext k
      by_cases hk : k = k_dst
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]
  | cons c rest ih =>
      simp only [pushConstStmt, Turing.TM2.stepAux]
      rw [ih (Function.update S k_dst (c :: S k_dst))]
      congr 1; funext k
      by_cases hk : k = k_dst
      · subst hk; simp [Function.update]
      · simp [Function.update, hk]

/-- Generic 1-pass stack-pop-and-dual-push loop transferring `k_src` in reverse onto both
`k_dst₁` and `k_dst₂`. -/
def dupRevTransferStmt {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k_src k_dst₁ k_dst₂ : K)
    (map₁ : Γ k_src → Γ k_dst₁) (dflt₁ : Γ k_dst₁)
    (map₂ : Γ k_src → Γ k_dst₂) (dflt₂ : Γ k_dst₂)
    (getOpt : σ → Option (Γ k_src)) (setOpt : σ → Option (Γ k_src) → σ)
    (lbl nextLbl : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  .pop k_src (fun v x => setOpt v x)
    (.branch (fun v => (getOpt v).isSome)
      (.push k_dst₁ (fun v => Option.elim (getOpt v) dflt₁ map₁)
        (.push k_dst₂ (fun v => Option.elim (getOpt v) dflt₂ map₂)
          (.load (fun v => setOpt v none) (.goto fun _ => lbl))))
      (.load (fun v => setOpt v none) (.goto fun _ => nextLbl)))

lemma dupRevTransfer_evals {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ)
    (k_src k_dst₁ k_dst₂ : K)
    (hne₀₁ : k_src ≠ k_dst₁) (hne₀₂ : k_src ≠ k_dst₂) (hne₁₂ : k_dst₁ ≠ k_dst₂)
    (map₁ : Γ k_src → Γ k_dst₁) (dflt₁ : Γ k_dst₁)
    (map₂ : Γ k_src → Γ k_dst₂) (dflt₂ : Γ k_dst₂)
    (getOpt : σ → Option (Γ k_src)) (setOpt : σ → Option (Γ k_src) → σ)
    (hget_set : ∀ v o, getOpt (setOpt v o) = o)
    (hset_set : ∀ v o₁ o₂, setOpt (setOpt v o₁) o₂ = setOpt v o₂)
    (hset_get : ∀ v, setOpt v (getOpt v) = v)
    (lbl nextLbl : Λ)
    (hM : M lbl = dupRevTransferStmt k_src k_dst₁ k_dst₂ map₁ dflt₁ map₂ dflt₂
      getOpt setOpt lbl nextLbl) :
    ∀ (xs : List (Γ k_src)) (v : σ) (S : ∀ k, List (Γ k)),
      getOpt v = none →
      S k_src = xs →
      (flip bind (Turing.TM2.step M))^[xs.length + 1] (some ⟨some lbl, v, S⟩) =
        some ⟨some nextLbl, v,
          Function.update
            (Function.update (Function.update S k_src []) k_dst₁
              ((xs.map map₁).reverse ++ S k_dst₁))
            k_dst₂ ((xs.map map₂).reverse ++ S k_dst₂)⟩
  | [], v, S, hv0, hS => by
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some,
        Turing.TM2.step, hM, dupRevTransferStmt, Turing.TM2.stepAux, hS, List.head?_nil,
        List.tail_nil, hget_set, Option.isSome_none, cond, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      rw [hv_eq]
      congr 2; funext k
      by_cases hk2 : k = k_dst₂
      · subst hk2; simp [Function.update, hne₀₂.symm]
      · by_cases hk1 : k = k_dst₁
        · subst hk1; simp [Function.update, hk2, hne₀₁.symm]
        · by_cases hk0 : k = k_src
          · subst hk0; simp [Function.update, hk2, hk1]
          · simp [Function.update, hk2, hk1, hk0]
  | x :: rest, v, S, hv0, hS => by
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      simp only [Turing.TM2.step, hM, dupRevTransferStmt, Turing.TM2.stepAux, hS, List.head?_cons,
        List.tail_cons, hget_set, Option.isSome_some, cond, Option.elim_some, hset_set]
      have hv_eq : setOpt v none = v := by rw [← hv0, hset_get]
      have hd1 : Function.update S k_src rest k_dst₁ = S k_dst₁ :=
        Function.update_of_ne hne₀₁.symm ..
      have hd2 : Function.update (Function.update S k_src rest) k_dst₁
          (map₁ x :: S k_dst₁) k_dst₂ = S k_dst₂ := by
        rw [Function.update_of_ne hne₁₂.symm, Function.update_of_ne hne₀₂.symm]
      rw [hv_eq, hd1, hd2]
      let S' := Function.update
        (Function.update (Function.update S k_src rest) k_dst₁ (map₁ x :: S k_dst₁))
        k_dst₂ (map₂ x :: S k_dst₂)
      have hS'_src : S' k_src = rest := by
        dsimp [S']
        rw [Function.update_of_ne hne₀₂, Function.update_of_ne hne₀₁, Function.update_self]
      change (flip bind (Turing.TM2.step M))^[rest.length + 1] (some ⟨some lbl, v, S'⟩) = _
      rw [dupRevTransfer_evals M k_src k_dst₁ k_dst₂ hne₀₁ hne₀₂ hne₁₂
        map₁ dflt₁ map₂ dflt₂ getOpt setOpt hget_set hset_set hset_get lbl nextLbl hM
        rest v S' hv0 hS'_src]
      congr 2; funext k
      by_cases hk2 : k = k_dst₂
      · subst hk2; simp [S', Function.update]
      · by_cases hk1 : k = k_dst₁
        · subst hk1; simp [S', Function.update, hk2]
        · by_cases hk0 : k = k_src
          · subst hk0; simp [Function.update, hk2, hk1]
          · simp [S', Function.update, hk2, hk1, hk0]

end TruthMines.Core.Complexity.FiniteStackTM2
end
