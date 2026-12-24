module

public import Mathlib.Computability.Encoding
public import Mathlib.Computability.Language
public import Mathlib.Computability.TuringMachine.Computable
public import TruthMines.Core.Complexity.FiniteStackTM2.Certificates

/-!
# Uniform polynomial-time complexity classes and reductions

Standard definitions of `InP`, `InNP`, `PolyTimeReducible`, `NPHard`, and `NPComplete` built
directly on Mathlib's `Turing.TM2ComputableInPolyTime`, `Computability.Language`,
`Computability.encodingProd`, `Computability.encodingList`, and `Computability.encodeBool`,
together with `TruthMines.Core.Complexity.FiniteStackTM2`.

We also prove `finStackOfTM2`: every Mathlib `TM2ComputableInPolyTime` machine with a finite
output alphabet induces a `FinStackTM2ComputableInPolyTime` machine (finite alphabets on every
internal stack, not merely the input stack) with the exact same time polynomial, by restricting
every non-I/O stack to the finite set of symbols actually pushed by its program.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.CookLevin

open Computability Turing StateTransition
open scoped Classical
open TruthMines.Core.Complexity.FiniteStackTM2

/-! ### Restricting every internal stack alphabet of a `FinTM2` to a finite type -/

/-- The finite set of symbols pushed onto stack `k` by any `push k` inside statement `q`. -/
noncomputable def stmtPushes {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype σ] (k : K) : Turing.TM2.Stmt Γ Λ σ → Finset (Γ k)
  | .push k' f q =>
      if h : k' = k then
        Finset.univ.image (fun v : σ => h ▸ f v) ∪ stmtPushes k q
      else
        stmtPushes k q
  | .peek _ _ q => stmtPushes k q
  | .pop _ _ q => stmtPushes k q
  | .load _ q => stmtPushes k q
  | .branch _ q₁ q₂ => stmtPushes k q₁ ∪ stmtPushes k q₂
  | .goto _ => ∅
  | .halt => ∅

/-- The finite set of symbols ever pushed onto stack `k` by `tm : FinTM2`. -/
noncomputable def tmPushed (tm : FinTM2) (k : tm.K) : Finset (tm.Γ k) :=
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : Fintype tm.Λ := tm.ΛFin
  let _ : Fintype tm.σ := tm.σFin
  Finset.univ.biUnion fun l : tm.Λ => stmtPushes k (tm.m l)

/-- Stack alphabet obtained by keeping `k₀` and `k₁` unchanged and restricting every auxiliary
stack `k ≠ k₀, k₁` to `tmPushed tm k`. -/
abbrev restrictedΓ (tm : FinTM2) (k : tm.K) : Type :=
  if k = tm.k₀ ∨ k = tm.k₁ then tm.Γ k else { x : tm.Γ k // x ∈ tmPushed tm k }

/-- Extract the underlying `tm.Γ k` symbol from `restrictedΓ tm k`. -/
def restrictedVal (tm : FinTM2) {k : tm.K} (x : restrictedΓ tm k) : tm.Γ k :=
  if h : k = tm.k₀ ∨ k = tm.k₁ then
    cast (by simp [restrictedΓ, h]) x
  else
    (cast (by simp [restrictedΓ, h]) x : { y : tm.Γ k // y ∈ tmPushed tm k }).val

/-- Lift a `tm.Γ k` symbol satisfying membership in `tmPushed tm k` into `restrictedΓ tm k`. -/
def restrictedMk (tm : FinTM2) {k : tm.K} (x : tm.Γ k)
    (hx : ¬(k = tm.k₀ ∨ k = tm.k₁) → x ∈ tmPushed tm k) : restrictedΓ tm k :=
  if h : k = tm.k₀ ∨ k = tm.k₁ then
    cast (by simp [restrictedΓ, h]) x
  else
    cast (by simp [restrictedΓ, h]) (⟨x, hx h⟩ : { y : tm.Γ k // y ∈ tmPushed tm k })

@[simp]
lemma restrictedVal_restrictedMk (tm : FinTM2) {k : tm.K} (x : tm.Γ k)
    (hx : ¬(k = tm.k₀ ∨ k = tm.k₁) → x ∈ tmPushed tm k) :
    restrictedVal tm (restrictedMk tm x hx) = x := by
  unfold restrictedVal restrictedMk
  by_cases h : k = tm.k₀ ∨ k = tm.k₁ <;> simp [h]

lemma restrictedMk_restrictedVal (tm : FinTM2) {k : tm.K} (x : restrictedΓ tm k)
    (hx : ¬(k = tm.k₀ ∨ k = tm.k₁) → restrictedVal tm x ∈ tmPushed tm k) :
    restrictedMk tm (restrictedVal tm x) hx = x := by
  unfold restrictedVal restrictedMk
  by_cases h : k = tm.k₀ ∨ k = tm.k₁ <;> simp [h]

/-- Restrict a statement `q` whose pushes all lie in `tmPushed tm` to `restrictedΓ tm`. -/
noncomputable def restrictStmt (tm : FinTM2) :
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) →
      (∀ (k : tm.K), @stmtPushes tm.K tm.Γ tm.Λ tm.σ tm.σFin k q ⊆ tmPushed tm k) →
      Turing.TM2.Stmt (restrictedΓ tm) tm.Λ tm.σ
  | .push k f q, hsub =>
      .push k
        (fun v => restrictedMk tm (f v) fun _ => by
          refine hsub k ?_
          simp only [stmtPushes, ↓reduceDIte, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact Or.inl ⟨v, rfl⟩)
        (restrictStmt tm q fun k' x hx => by
          refine hsub k' ?_
          simp only [stmtPushes]
          split_ifs
          · exact Finset.mem_union_right _ hx
          · exact hx)
  | .peek k f q, hsub =>
      .peek k (fun v o => f v (o.map (restrictedVal tm))) (restrictStmt tm q hsub)
  | .pop k f q, hsub =>
      .pop k (fun v o => f v (o.map (restrictedVal tm))) (restrictStmt tm q hsub)
  | .load a q, hsub =>
      .load a (restrictStmt tm q hsub)
  | .branch f q₁ q₂, hsub =>
      .branch f
        (restrictStmt tm q₁ fun k x hx => by
          let _ : Fintype tm.σ := tm.σFin
          exact hsub k (Finset.mem_union_left _ hx))
        (restrictStmt tm q₂ fun k x hx => by
          let _ : Fintype tm.σ := tm.σFin
          exact hsub k (Finset.mem_union_right _ hx))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

/-- The restricted `FinTM2` with genuinely finite alphabets on every stack (given
`Fintype (tm.Γ tm.k₁)`). -/
noncomputable abbrev restrictedFinTM2 (tm : FinTM2) : FinTM2 :=
  letI : Fintype tm.K := tm.kFin
  letI : Fintype tm.Λ := tm.ΛFin
  let _ : Fintype tm.σ := tm.σFin
  letI : Fintype (restrictedΓ tm tm.k₀) := by
    change Fintype (if tm.k₀ = tm.k₀ ∨ tm.k₀ = tm.k₁ then tm.Γ tm.k₀ else _)
    simp only [true_or, ↓reduceIte]
    exact tm.Γk₀Fin
  { K := tm.K
    k₀ := tm.k₀
    k₁ := tm.k₁
    Γ := restrictedΓ tm
    Λ := tm.Λ
    main := tm.main
    σ := tm.σ
    initialState := tm.initialState
    m := fun l => restrictStmt tm (tm.m l) fun k x hx =>
      Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩ }

@[instance_reducible]
noncomputable def restrictedΓ_fintype (tm : FinTM2) [Fintype (tm.Γ tm.k₁)] (k : tm.K) :
    Fintype (restrictedΓ tm k) := by
  dsimp [restrictedΓ]
  by_cases h0 : k = tm.k₀
  · subst h0; simp only [true_or, ↓reduceIte]; exact tm.Γk₀Fin
  · by_cases h1 : k = tm.k₁
    · subst h1; simp only [or_true, ↓reduceIte]; infer_instance
    · simp only [h0, h1, or_self, ↓reduceIte]; infer_instance

private lemma stepAux_restrictStmt (tm : FinTM2)
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ)
    (hsub : ∀ (k : tm.K), @stmtPushes tm.K tm.Γ tm.Λ tm.σ tm.σFin k q ⊆ tmPushed tm k)
    (v : tm.σ) (S : ∀ k, List (restrictedΓ tm k)) :
    letI : DecidableEq tm.K := tm.kDecidableEq
    let unmap : (∀ k, List (restrictedΓ tm k)) → (∀ k, List (tm.Γ k)) :=
      fun T k => (T k).map (restrictedVal tm)
    let r := Turing.TM2.stepAux (restrictStmt tm q hsub) v S
    let u := Turing.TM2.stepAux q v (unmap S)
    r.l = u.l ∧ r.var = u.var ∧ unmap r.stk = u.stk := by
  induction q generalizing v S with
  | push k f q ih =>
      dsimp only [restrictStmt, Turing.TM2.stepAux]
      have hsub_q : ∀ k', @stmtPushes tm.K tm.Γ tm.Λ tm.σ tm.σFin k' q ⊆ tmPushed tm k' :=
        fun k' x hx => hsub k' (by simp only [stmtPushes]; split_ifs <;> [exact Finset.mem_union_right _ hx; exact hx])
      have hmem : ¬(k = tm.k₀ ∨ k = tm.k₁) → f v ∈ tmPushed tm k := fun _ =>
        hsub k (by simp only [stmtPushes, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; exact Or.inl ⟨v, rfl⟩)
      have h := ih hsub_q v (Function.update S k (restrictedMk tm (f v) hmem :: S k))
      have hstk : (fun k' => (Function.update S k (restrictedMk tm (f v) hmem :: S k) k').map
          (restrictedVal tm)) =
          Function.update (fun k' => (S k').map (restrictedVal tm)) k
            (f v :: (S k).map (restrictedVal tm)) := by
        funext k'
        by_cases hk : k' = k
        · subst hk; simp [Function.update, restrictedVal_restrictedMk]
        · simp [Function.update, hk]
      simpa only [hstk] using h
  | peek k f q ih =>
      dsimp only [restrictStmt, Turing.TM2.stepAux]
      have hhead : ((S k).head?.map (restrictedVal tm)) =
          ((S k).map (restrictedVal tm)).head? := by
        cases S k <;> rfl
      simpa only [hhead] using ih hsub (f v ((S k).map (restrictedVal tm)).head?) S
  | pop k f q ih =>
      dsimp only [restrictStmt, Turing.TM2.stepAux]
      have hhead : ((S k).head?.map (restrictedVal tm)) =
          ((S k).map (restrictedVal tm)).head? := by
        cases S k <;> rfl
      have hstk : (fun k' => (Function.update S k (S k).tail k').map (restrictedVal tm)) =
          Function.update (fun k' => (S k').map (restrictedVal tm)) k
            ((S k).map (restrictedVal tm)).tail := by
        funext k'
        by_cases hk : k' = k
        · subst hk; simp [Function.update, List.map_tail]
        · simp [Function.update, hk]
      simpa only [hhead, hstk] using
        ih hsub (f v ((S k).map (restrictedVal tm)).head?) (Function.update S k (S k).tail)
  | load a q ih =>
      exact ih hsub (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      dsimp only [restrictStmt, Turing.TM2.stepAux]
      cases f v <;> [exact ih₂ _ v S; exact ih₁ _ v S]
  | goto f => exact ⟨rfl, rfl, rfl⟩
  | halt => exact ⟨rfl, rfl, rfl⟩

/-- Every Mathlib `TM2ComputableInPolyTime` machine with a finite output alphabet yields a
`FinStackTM2ComputableInPolyTime` machine (with `Fintype` on every internal stack alphabet)
and the exact same time polynomial. -/
noncomputable def finStackOfTM2
    {α β αΓ βΓ : Type} [Fintype βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : TM2ComputableInPolyTime ea eb f) :
    FinStackTM2ComputableInPolyTime ea eb f :=
  letI : Fintype (hf.tm.Γ hf.tm.k₁) := Fintype.ofEquiv βΓ hf.outputAlphabet.symm
  let e₀ : restrictedΓ hf.tm hf.tm.k₀ ≃ hf.tm.Γ hf.tm.k₀ :=
    { toFun := restrictedVal hf.tm
      invFun := fun x => restrictedMk hf.tm x fun h => (h (Or.inl rfl)).elim
      left_inv := fun x => restrictedMk_restrictedVal hf.tm x fun h => (h (Or.inl rfl)).elim
      right_inv := fun x => restrictedVal_restrictedMk hf.tm x fun h => (h (Or.inl rfl)).elim }
  let e₁ : restrictedΓ hf.tm hf.tm.k₁ ≃ hf.tm.Γ hf.tm.k₁ :=
    { toFun := restrictedVal hf.tm
      invFun := fun x => restrictedMk hf.tm x fun h => (h (Or.inr rfl)).elim
      left_inv := fun x => restrictedMk_restrictedVal hf.tm x fun h => (h (Or.inr rfl)).elim
      right_inv := fun x => restrictedVal_restrictedMk hf.tm x fun h => (h (Or.inr rfl)).elim }
  let unmapCfg : (restrictedFinTM2 hf.tm).Cfg → hf.tm.Cfg := fun c =>
    ⟨c.l, c.var, fun k => (c.stk k).map (restrictedVal hf.tm)⟩
  let hstep : ∀ c : (restrictedFinTM2 hf.tm).Cfg,
      ((restrictedFinTM2 hf.tm).step c).map unmapCfg = hf.tm.step (unmapCfg c) := by
    rintro ⟨ol, v, S⟩
    cases ol with
    | none => rfl
    | some l =>
        have hsub_l : ∀ k', @stmtPushes hf.tm.K hf.tm.Γ hf.tm.Λ hf.tm.σ hf.tm.σFin k' (hf.tm.m l) ⊆ tmPushed hf.tm k' :=
          fun k' x hx => by
            let _ : Fintype hf.tm.Λ := hf.tm.ΛFin
            exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩
        have h := stepAux_restrictStmt hf.tm (hf.tm.m l) hsub_l v S
        change some (unmapCfg (Turing.TM2.stepAux (restrictStmt hf.tm (hf.tm.m l) _) v S)) =
          some (Turing.TM2.stepAux (hf.tm.m l) v (fun k => (S k).map (restrictedVal hf.tm)))
        congr 1
        rcases hr : Turing.TM2.stepAux (restrictStmt hf.tm (hf.tm.m l) hsub_l) v S with ⟨rl, rv, rS⟩
        rcases hu : Turing.TM2.stepAux (hf.tm.m l) v (fun k => (S k).map (restrictedVal hf.tm)) with ⟨ul, uv, uS⟩
        dsimp only at h
        rw [hr, hu] at h
        dsimp only at h
        rcases h with ⟨hl, hv, hs⟩
        dsimp only [unmapCfg]
        rw [hl, hv, hs]
  let hiter : ∀ (n : ℕ) (c : (restrictedFinTM2 hf.tm).Cfg),
      ((flip bind (restrictedFinTM2 hf.tm).step)^[n] (some c)).map unmapCfg =
        (flip bind hf.tm.step)^[n] (some (unmapCfg c)) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
        intro c
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          flip_bind_some, flip_bind_some]
        have hs := hstep c
        cases hr : (restrictedFinTM2 hf.tm).step c with
        | none =>
            rw [hr] at hs
            simp only [Option.map_none] at hs
            rw [← hs, iterate_flip_bind_none, iterate_flip_bind_none, Option.map_none]
        | some c' =>
            rw [hr] at hs
            simp only [Option.map_some] at hs
            rw [← hs]
            exact ih c'
  let unmap_inj : Function.Injective unmapCfg := by
    rintro ⟨l₁, v₁, S₁⟩ ⟨l₂, v₂, S₂⟩ h
    simp only [unmapCfg] at h
    have hl : l₁ = l₂ := congrArg Turing.TM2.Cfg.l h
    have hv : v₁ = v₂ := congrArg Turing.TM2.Cfg.var h
    have hstk : ∀ k, (S₁ k).map (restrictedVal hf.tm) = (S₂ k).map (restrictedVal hf.tm) :=
      fun k => congrFun (congrArg Turing.TM2.Cfg.stk h) k
    have hS : S₁ = S₂ := by
      funext k
      refine List.map_injective_iff.mpr ?_ (hstk k)
      intro x y hxy
      unfold restrictedVal at hxy
      by_cases hcond : k = hf.tm.k₀ ∨ k = hf.tm.k₁
      · simp only [hcond, ↓reduceDIte] at hxy
        exact eq_of_heq ((cast_heq _ x).symm.trans ((heq_of_eq hxy).trans (cast_heq _ y)))
      · simp only [hcond, ↓reduceDIte] at hxy
        exact eq_of_heq ((cast_heq _ x).symm.trans ((heq_of_eq (Subtype.ext hxy)).trans (cast_heq _ y)))
    cases hl; cases hv; cases hS; rfl
  { toTM2 :=
      { tm := (restrictedFinTM2 hf.tm)
        inputAlphabet := e₀.trans hf.inputAlphabet
        outputAlphabet := e₁.trans hf.outputAlphabet
        time := hf.time
        outputsFun := fun a => by
          have hout := hf.outputsFun a
          let inR : List ((restrictedFinTM2 hf.tm).Γ (restrictedFinTM2 hf.tm).k₀) :=
            List.map (e₀.trans hf.inputAlphabet).invFun (ea a)
          let outR : List ((restrictedFinTM2 hf.tm).Γ (restrictedFinTM2 hf.tm).k₁) :=
            List.map (e₁.trans hf.outputAlphabet).invFun (eb (f a))
          have hinit : unmapCfg (initList (restrictedFinTM2 hf.tm) inR) =
              initList hf.tm (List.map hf.inputAlphabet.invFun (ea a)) := by
            dsimp only [unmapCfg, initList, restrictedFinTM2, inR]
            congr 1; funext k
            by_cases hk : k = hf.tm.k₀
            · subst hk
              simp [List.map_map, Function.comp_def, e₀, restrictedVal_restrictedMk]
            · simp [hk]
          have hhalt : unmapCfg (haltList (restrictedFinTM2 hf.tm) outR) =
              haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a))) := by
            dsimp only [unmapCfg, haltList, restrictedFinTM2, outR]
            congr 1; funext k
            by_cases hk : k = hf.tm.k₁
            · subst hk
              simp [List.map_map, Function.comp_def, e₁, restrictedVal_restrictedMk]
            · simp [hk]
          have hrun := hiter hout.steps (initList (restrictedFinTM2 hf.tm) inR)
          have hev : (flip bind hf.tm.step)^[hout.steps]
              (some (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a)))) =
              some (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))) :=
            hout.evals_in_steps
          rw [hinit, hev, ← hhalt] at hrun
          cases hr : (flip bind (restrictedFinTM2 hf.tm).step)^[hout.steps] (some (initList (restrictedFinTM2 hf.tm) inR)) with
          | none => rw [hr] at hrun; cases hrun
          | some c_end =>
              rw [hr] at hrun
              simp only [Option.map_some, Option.some.injEq] at hrun
              have hc : c_end = haltList (restrictedFinTM2 hf.tm) outR := unmap_inj hrun
              exact ⟨⟨hout.steps, hr.trans (congrArg some hc)⟩, hout.steps_le_m⟩ }
    stkAlphabetFin := restrictedΓ_fintype hf.tm }

/-! ### Standard complexity classes and polynomial-time reductions -/

/-- Canonical pair encoding of `(x, w) : List Bool × List Bool` over `Bool ⊕ Bool`, reusing
Mathlib's `encodingProd` and `encodingList`. -/
abbrev pairBoolEncoding : Encoding (List Bool × List Bool) (Bool ⊕ Bool) :=
  encodingProd (encodingList Bool) (encodingList Bool)

/-- Decision problem `L : Language αΓ` is in `P` if some `f : List αΓ → Bool` deciding `L` is
computable in polynomial time by a Mathlib `Turing.FinTM2`. -/
def InP {αΓ : Type} (L : Language αΓ) : Prop :=
  ∃ f : List αΓ → Bool,
    (∀ x, x ∈ L ↔ f x = true) ∧
    Nonempty (TM2ComputableInPolyTime (id : List αΓ → List αΓ) encodeBool f)

/-- Decision problem `L : Language αΓ` is in `NP` if there exist a polynomial `p` and a
polynomial-time verifier `V : List αΓ × List Bool → Bool` such that `x ∈ L` iff there is a
witness `w : List Bool` with `w.length ≤ p.eval x.length` and `V (x, w) = true`. -/
def InNP {αΓ : Type} (L : Language αΓ) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List αΓ × List Bool → Bool),
    (∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
    Nonempty (TM2ComputableInPolyTime
      (encodingProd (encodingList αΓ) (encodingList Bool)).encode encodeBool V)

/-- Polynomial-time many-one reduction `L₁ ≤_p L₂`. -/
def PolyTimeReducible {αΓ βΓ : Type} (L₁ : Language αΓ) (L₂ : Language βΓ) : Prop :=
  ∃ f : List αΓ → List βΓ,
    (∀ x, x ∈ L₁ ↔ f x ∈ L₂) ∧
    Nonempty (TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) f)

/-- A binary-encoded language `L` is `NP`-hard if every binary language in `NP` reduces to it
in polynomial time. -/
def NPHard {βΓ : Type} (L : Language βΓ) : Prop :=
  ∀ L' : Language Bool, InNP L' → PolyTimeReducible L' L

/-- A language `L` is `NP`-complete if it is in `NP` and `NP`-hard. -/
def NPComplete {βΓ : Type} (L : Language βΓ) : Prop :=
  InNP L ∧ NPHard L

/-! ### Reflexivity, transitivity, and closure properties -/

theorem PolyTimeReducible.refl {αΓ : Type} [Fintype αΓ] (L : Language αΓ) :
    PolyTimeReducible L L :=
  ⟨id, fun _ => Iff.rfl, ⟨idComputableInPolyTime id⟩⟩

theorem PolyTimeReducible.trans {αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {L₁ : Language αΓ} {L₂ : Language βΓ} {L₃ : Language γΓ}
    (h₁ : PolyTimeReducible L₁ L₂) (h₂ : PolyTimeReducible L₂ L₃) :
    PolyTimeReducible L₁ L₃ := by
  rcases h₁ with ⟨f, hf_iff, ⟨hf_tm⟩⟩
  rcases h₂ with ⟨g, hg_iff, ⟨hg_tm⟩⟩
  exact ⟨g ∘ f, fun x => (hf_iff x).trans (hg_iff (f x)), ⟨compComputableInPolyTime hf_tm hg_tm⟩⟩

theorem InP.of_reducible {αΓ βΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {L₁ : Language αΓ} {L₂ : Language βΓ}
    (hred : PolyTimeReducible L₁ L₂) (hP : InP L₂) : InP L₁ := by
  rcases hred with ⟨f, hf_iff, ⟨hf_tm⟩⟩
  rcases hP with ⟨g, hg_iff, ⟨hg_tm⟩⟩
  exact ⟨g ∘ f, fun x => (hf_iff x).trans (hg_iff (f x)), ⟨compComputableInPolyTime hf_tm hg_tm⟩⟩

theorem NPHard.of_reducible {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ]
    {L₁ : Language αΓ} {L₂ : Language βΓ}
    (hhard : NPHard L₁) (hred : PolyTimeReducible L₁ L₂) : NPHard L₂ :=
  fun L' hL' => (hhard L' hL').trans hred

theorem NPComplete.of_reducible {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ]
    {L₁ : Language αΓ} {L₂ : Language βΓ}
    (hcomp : NPComplete L₁) (hred : PolyTimeReducible L₁ L₂) (hNP : InNP L₂) : NPComplete L₂ :=
  ⟨hNP, hcomp.2.of_reducible hred⟩

end TruthMines.Core.Complexity.CookLevin
