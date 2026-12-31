/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Set.Finite.Basic
public import TruthMines.Core.Computability.MyhillAndCreativeSets.CreativeAndSimple

/-!
# The Rice–Shapiro Theorem

This module formalizes the Rice–Shapiro Theorem (1956), characterizing recursively enumerable
extensional index sets of partial computable functions in terms of computably enumerable
families of finite partial functions:

1. **Extension order and finite partial functions** (`PartFunSub`, `IsFinitePartFun`,
   `finitePartFun`, `isFinitePartFun_finitePartFun`, `partrec_finitePartFun`,
   `exists_finitePartFun_eq`): representation of finite partial functions `ℕ →. ℕ` via
   association lists `List (ℕ × ℕ)` and `List.lookup`.
2. **Rice–Shapiro Theorem (1956)** (`rice_shapiro`, `rice_shapiro_nat`,
   `rice_shapiro_semantic`): for any class `𝒞 : Set (ℕ →. ℕ)`, the index set
   `{c : Nat.Partrec.Code | c.eval ∈ 𝒞}` is recursively enumerable if and only if
   `𝒞` is determined on partial computable functions by its finite members
   (`∀ f, Nat.Partrec f → (f ∈ 𝒞 ↔ ∃ θ finite, θ ⊆ f ∧ θ ∈ 𝒞)`) and the canonical codes
   of finite partial functions in `𝒞` form an r.e. set.
3. **Structural corollaries** (`rice_shapiro_mono`, `rice_shapiro_compact`): upward closure
   (monotonicity) and finite-support witness property (compactness) of r.e. index sets.
4. **Non-r.e. index set applications** (`not_rePred_tot`, `not_rePred_not_tot`,
   `not_rePred_empty`, `not_rePred_finDom`, `not_rePred_infDom`): proofs that `Tot`, `¬ Tot`,
   `Empty`, `Fin`, and `Inf` are not recursively enumerable.

## References

- H. G. Rice, *On completely recursively enumerable classes and their key arrays*,
  J. Symbolic Logic 21 (1956), 304–308.
- H. Rogers, Jr., *Theory of Recursive Functions and Effective Computability*,
  McGraw-Hill, 1967, Chapter 14.
- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapter II (§II.2).
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 2.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Computability.MyhillAndCreativeSets

open Denumerable Nat.Partrec

/-! ### Partial Function Extension Order and Finite Partial Functions -/

/-- Graph inclusion (extension order) on partial functions `ℕ →. ℕ`:
`PartFunSub θ f` holds iff every defined value of `θ` is also attained by `f`. -/
def PartFunSub (θ f : ℕ →. ℕ) : Prop :=
  ∀ x y, y ∈ θ x → y ∈ f x

theorem partFunSub_refl (f : ℕ →. ℕ) : PartFunSub f f :=
  fun _ _ h => h

theorem PartFunSub.trans {f g h : ℕ →. ℕ} (h₁ : PartFunSub f g) (h₂ : PartFunSub g h) :
    PartFunSub f h :=
  fun x y hy => h₂ x y (h₁ x y hy)

theorem partFunSub_none (f : ℕ →. ℕ) : PartFunSub (fun _ => Part.none) f :=
  fun _ _ h => by simp at h

theorem partFunSub_eq_of_dom {θ f : ℕ →. ℕ} (h : PartFunSub θ f) {x : ℕ} (hx : (θ x).Dom) :
    θ x = f x := by
  ext y
  constructor
  · exact h x y
  · intro hy
    have hget : (θ x).get hx ∈ θ x := Part.get_mem hx
    have hgetf : (θ x).get hx ∈ f x := h x _ hget
    have heq : y = (θ x).get hx := Part.mem_unique hy hgetf
    exact heq ▸ hget

/-- A partial function `θ : ℕ →. ℕ` is *finite* if its domain `{x | (θ x).Dom}` is finite. -/
def IsFinitePartFun (θ : ℕ →. ℕ) : Prop :=
  Set.Finite {x | (θ x).Dom}

/-- The finite partial function `ℕ →. ℕ` represented by an association list `l : List (ℕ × ℕ)`,
mapping `x` to `List.lookup x l`. -/
def finitePartFun (l : List (ℕ × ℕ)) (x : ℕ) : Part ℕ :=
  (List.lookup x l : Option ℕ)

private lemma mem_of_lookup_eq_some_rs {l : List (ℕ × ℕ)} {x y : ℕ}
    (h : List.lookup x l = some y) : (x, y) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases hxa : (x == a) = true
    · rw [hxa] at h
      simp only [Option.some.injEq] at h
      have hxaeq : x = a := beq_iff_eq.mp hxa
      subst hxaeq
      subst h
      exact List.mem_cons_self
    · have hxaf : (x == a) = false := Bool.eq_false_iff.mpr hxa
      rw [hxaf] at h
      exact List.mem_cons_of_mem _ (ih h)

private lemma lookup_ne_none_of_mem {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ l) :
    (List.lookup p.1 l).isSome := by
  induction l with
  | nil => simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup]
    by_cases hpa : (p.1 == a) = true
    · simp [hpa]
    · have hpaf : (p.1 == a) = false := Bool.eq_false_iff.mpr hpa
      rw [hpaf]
      rcases List.mem_cons.mp hp with rfl | htl
      · exfalso
        exact hpa (beq_iff_eq.mpr rfl)
      · exact ih htl

theorem isFinitePartFun_finitePartFun (l : List (ℕ × ℕ)) :
    IsFinitePartFun (finitePartFun l) := by
  refine (l.map Prod.fst).finite_toSet.subset fun x hx => ?_
  rcases Part.dom_iff_mem.mp hx with ⟨y, hy⟩
  have hlu : List.lookup x l = some y := Option.mem_def.mp (Part.mem_coe.mp hy)
  exact List.mem_map.mpr ⟨(x, y), mem_of_lookup_eq_some_rs hlu, rfl⟩

private lemma computable_listLookup_rs :
    Computable (fun p : ℕ × List (ℕ × ℕ) => List.lookup p.1 p.2) :=
  Primrec.to_comp (Primrec.listLookup (α := ℕ) (β := ℕ))

theorem partrec_finitePartFun (l : List (ℕ × ℕ)) : Nat.Partrec (finitePartFun l) := by
  have hcomp : Computable (fun x : ℕ => List.lookup x l) :=
    computable_listLookup_rs.comp (Computable.pair Computable.id (Computable.const l))
  exact Partrec.nat_iff.mp (Computable.ofOption hcomp)

private lemma lookup_map_key {ks : List ℕ} {v : ℕ → ℕ} {x : ℕ} :
    List.lookup x (ks.map fun k => (k, v k)) = if x ∈ ks then some (v x) else none := by
  induction ks with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa
      simp
    · have hbeq : (x == a) = false := Bool.eq_false_iff.mpr fun h => hxa (beq_iff_eq.mp h)
      rw [hbeq, ih]
      simp [hxa]

/-- Every partial function with finite domain is represented by some association list. -/
theorem exists_finitePartFun_eq {θ : ℕ →. ℕ} (hθ : IsFinitePartFun θ) :
    ∃ l : List (ℕ × ℕ), finitePartFun l = θ := by
  classical
  let ks : List ℕ := hθ.toFinset.toList
  let v : ℕ → ℕ := fun x => if hx : (θ x).Dom then (θ x).get hx else 0
  let l : List (ℕ × ℕ) := ks.map fun k => (k, v k)
  refine ⟨l, funext fun x => ?_⟩
  unfold finitePartFun
  rw [show List.lookup x l = if x ∈ ks then some (v x) else none from lookup_map_key]
  have hx_mem : x ∈ ks ↔ (θ x).Dom := by
    simp [ks, hθ.mem_toFinset]
  by_cases hx : (θ x).Dom
  · have hxk : x ∈ ks := hx_mem.mpr hx
    simp only [hxk, ↓reduceIte, v, hx, ↓reduceDIte]
    ext y
    simp only [Part.mem_coe, Option.mem_def, Option.some.injEq]
    constructor
    · rintro rfl
      exact Part.get_mem hx
    · intro hy
      exact (Part.mem_unique hy (Part.get_mem hx)).symm
  · have hxk : x ∉ ks := fun h => hx (hx_mem.mp h)
    simp only [hxk, ↓reduceIte]
    ext y
    simp only [Part.mem_coe, Option.mem_def, reduceCtorEq, false_iff]
    intro hy
    exact hx (Part.dom_iff_mem.mpr ⟨y, hy⟩)

/-! ### Semidecidability of Finite Extension Checks -/

private lemma partFunSub_finitePartFun_iff_exists_evaln (l : List (ℕ × ℕ)) (c : Code) :
    PartFunSub (finitePartFun l) c.eval ↔
      ∃ s : ℕ, ∀ p ∈ l, Code.evaln s c p.1 = List.lookup p.1 l := by
  constructor
  · intro hsub
    have haux : ∀ l' : List (ℕ × ℕ), (∀ p ∈ l', p ∈ l) →
        ∃ s : ℕ, ∀ p ∈ l', Code.evaln s c p.1 = List.lookup p.1 l := by
      intro l'
      induction l' with
      | nil =>
        intro _
        exact ⟨0, fun _ h => by simp at h⟩
      | cons hd tl ih =>
        intro hsub'
        rcases ih (fun p hp => hsub' p (List.mem_cons_of_mem _ hp)) with ⟨s₁, hs₁⟩
        have hhd_mem : hd ∈ l := hsub' hd List.mem_cons_self
        rcases Option.isSome_iff_exists.mp (lookup_ne_none_of_mem hhd_mem) with ⟨y, hy⟩
        have hy_fin : y ∈ finitePartFun l hd.1 := by
          simp [finitePartFun, hy]
        have hy_eval : y ∈ c.eval hd.1 := hsub hd.1 y hy_fin
        rcases Code.evaln_complete.mp hy_eval with ⟨s₂, hs₂⟩
        refine ⟨max s₁ s₂, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hptl
        · have hmono := Code.evaln_mono (le_max_right s₁ s₂) hs₂
          rw [Option.mem_def.mp hmono, hy]
        · have hp_mem : p ∈ l := hsub' p (List.mem_cons_of_mem _ hptl)
          rcases Option.isSome_iff_exists.mp (lookup_ne_none_of_mem hp_mem) with ⟨yp, hyp⟩
          have h1 : Code.evaln s₁ c p.1 = some yp := by rw [hs₁ p hptl, hyp]
          have hmono := Code.evaln_mono (le_max_left s₁ s₂) (Option.mem_def.mpr h1)
          rw [Option.mem_def.mp hmono, hyp]
    exact haux l fun _ h => h
  · rintro ⟨s, hs⟩ x y hy
    have hlu : List.lookup x l = some y := Option.mem_def.mp (Part.mem_coe.mp hy)
    have hmem : (x, y) ∈ l := mem_of_lookup_eq_some_rs hlu
    have hev : Code.evaln s c x = some y := by
      have h := hs (x, y) hmem
      simpa [hlu] using h
    exact Code.evaln_sound (Option.mem_def.mpr hev)

private lemma primrec_checkFiniteSub :
    Primrec (fun q : (ℕ × Code) × List (ℕ × ℕ) =>
      decide (∀ p ∈ q.2, Code.evaln q.1.1 q.1.2 p.1 = List.lookup p.1 q.2)) := by
  have hR : PrimrecRel (fun (p : ℕ × ℕ) (q : (ℕ × Code) × List (ℕ × ℕ)) =>
      Code.evaln q.1.1 q.1.2 p.1 = List.lookup p.1 q.2) := by
    have hev : Primrec (fun r : (ℕ × ℕ) × ((ℕ × Code) × List (ℕ × ℕ)) =>
        Code.evaln r.2.1.1 r.2.1.2 r.1.1) :=
      Code.primrec_evaln.comp
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
    have hlu : Primrec (fun r : (ℕ × ℕ) × ((ℕ × Code) × List (ℕ × ℕ)) =>
        List.lookup r.1.1 r.2.2) :=
      Primrec.listLookup.comp
        (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)
    exact Primrec.eq.comp hev hlu
  have hall : PrimrecRel (fun (L : List (ℕ × ℕ)) (q : (ℕ × Code) × List (ℕ × ℕ)) =>
      ∀ p ∈ L, Code.evaln q.1.1 q.1.2 p.1 = List.lookup p.1 q.2) :=
    PrimrecRel.forall_mem_list hR
  exact hall.decide.comp Primrec.snd Primrec.id

/-! ### Necessity Helpers: Compactness and Monotonicity Reductions -/

private def compactStep (cf c : Code) (x s : ℕ) : Option (Option ℕ) :=
  if (Code.evaln s c 0).isSome then some none
  else (Code.evaln s cf x).map some

private def compactFun (cf c : Code) (x : ℕ) : Part ℕ :=
  (Nat.rfindOpt (compactStep cf c x)).bind (fun o => (o : Part ℕ))

private lemma partrec_compactFun (cf : Code) :
    Partrec (fun p : Code × ℕ => compactFun cf p.1 p.2) := by
  have hstep : Computable₂ (fun (p : Code × ℕ) (s : ℕ) => compactStep cf p.1 p.2 s) := by
    have hp : Computable (fun q : (Code × ℕ) × ℕ => q.1) := Computable.fst
    have hc : Computable (fun q : (Code × ℕ) × ℕ => q.1.1) := Computable.fst.comp hp
    have hx : Computable (fun q : (Code × ℕ) × ℕ => q.1.2) := Computable.snd.comp hp
    have hs : Computable (fun q : (Code × ℕ) × ℕ => q.2) := Computable.snd
    have hev0 : Computable (fun q : (Code × ℕ) × ℕ => Code.evaln q.2 q.1.1 0) :=
      (Code.primrec_evaln.to_comp.comp
        (Computable.pair (Computable.pair hs hc) (Computable.const 0))).of_eq fun _ => rfl
    have hcond : Computable (fun q : (Code × ℕ) × ℕ => (Code.evaln q.2 q.1.1 0).isSome) :=
      (Primrec.option_isSome.to_comp.comp hev0).of_eq fun _ => rfl
    have hevf : Computable (fun q : (Code × ℕ) × ℕ => Code.evaln q.2 cf q.1.2) :=
      (Code.primrec_evaln.to_comp.comp
        (Computable.pair (Computable.pair hs (Computable.const cf)) hx)).of_eq fun _ => rfl
    have hmap : Computable (fun q : (Code × ℕ) × ℕ => (Code.evaln q.2 cf q.1.2).map some) :=
      (Computable.option_map hevf
        (Computable₂.mk ((Computable.option_some.comp Computable.snd).of_eq fun _ => rfl))).of_eq
        fun _ => rfl
    refine Computable₂.mk
      ((Computable.cond hcond (Computable.const (some (none : Option ℕ))) hmap).of_eq fun q => ?_)
    unfold compactStep
    by_cases h : (Code.evaln q.2 q.1.1 0).isSome <;> simp [h]
  have hrfind : Partrec (fun p : Code × ℕ => Nat.rfindOpt (compactStep cf p.1 p.2)) :=
    Partrec.rfindOpt hstep
  have hbind : Partrec₂ (fun (_ : Code × ℕ) (o : Option ℕ) => (o : Part ℕ)) :=
    Partrec.to₂ (Computable.ofOption Computable.snd)
  exact Partrec.bind hrfind hbind

private lemma compactFun_eq_of_not_dom {cf c : Code} (hnd : ¬ (c.eval 0).Dom) :
    compactFun cf c = cf.eval := by
  have hno : ∀ s, (Code.evaln s c 0).isSome = false := by
    intro s
    cases h : Code.evaln s c 0 with
    | none => rfl
    | some v => exact (hnd (Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound (Option.mem_def.mpr h)⟩)).elim
  funext x
  ext y
  simp only [compactFun, Part.mem_bind_iff, Part.mem_coe, Option.mem_def]
  constructor
  · rintro ⟨o, ho, rfl⟩
    rcases Nat.rfindOpt_spec ho with ⟨s, hs⟩
    simp only [compactStep, hno s, Bool.false_eq_true, ↓reduceIte, Option.mem_def,
      Option.map_eq_some_iff] at hs
    rcases hs with ⟨y', hy', hyEq⟩
    cases hyEq
    exact Code.evaln_sound (Option.mem_def.mpr hy')
  · intro hy
    rcases Code.evaln_complete.mp hy with ⟨s, hs⟩
    have hstep_s : some y ∈ compactStep cf c x s := by
      simp [compactStep, hno s, Option.mem_def.mp hs]
    have hdom : (Nat.rfindOpt (compactStep cf c x)).Dom :=
      Nat.rfindOpt_dom.mpr ⟨s, some y, hstep_s⟩
    rcases Part.dom_iff_mem.mp hdom with ⟨o, ho⟩
    rcases Nat.rfindOpt_spec ho with ⟨s', hs'⟩
    simp only [compactStep, hno s', Bool.false_eq_true, ↓reduceIte, Option.mem_def,
      Option.map_eq_some_iff] at hs'
    rcases hs' with ⟨y', hy', rfl⟩
    have hy'eval : y' ∈ cf.eval x := Code.evaln_sound (Option.mem_def.mpr hy')
    have hyEq : y' = y := Part.mem_unique hy'eval hy
    exact ⟨some y, hyEq ▸ ho, rfl⟩

private lemma compactFun_sub_and_finite_of_dom {cf c : Code} (hd : (c.eval 0).Dom) :
    PartFunSub (compactFun cf c) cf.eval ∧ IsFinitePartFun (compactFun cf c) := by
  rcases Part.dom_iff_mem.mp hd with ⟨v₀, hv₀⟩
  rcases Code.evaln_complete.mp hv₀ with ⟨s₀, hs₀⟩
  have hmem_bound : ∀ {x y}, y ∈ compactFun cf c x → y ∈ cf.eval x ∧ x < s₀ := by
    intro x y hy
    simp only [compactFun, Part.mem_bind_iff, Part.mem_coe, Option.mem_def] at hy
    rcases hy with ⟨o, ho, rfl⟩
    rcases Nat.rfindOpt_spec ho with ⟨s, hs⟩
    unfold compactStep at hs
    split_ifs at hs with hcond
    · simp at hs
    · simp only [Option.mem_def, Option.map_eq_some_iff] at hs
      rcases hs with ⟨y', hy', hyEq⟩
      cases hyEq
      have hlt : s < s₀ := by
        by_contra hge
        have hle : s₀ ≤ s := Nat.le_of_not_lt hge
        have hm := Code.evaln_mono hle hs₀
        exact hcond (by simp [Option.mem_def.mp hm])
      have hxb : x < s := Code.evaln_bound (Option.mem_def.mpr hy')
      exact ⟨Code.evaln_sound (Option.mem_def.mpr hy'), Nat.lt_trans hxb hlt⟩
  refine ⟨fun x y hy => (hmem_bound hy).1, ?_⟩
  refine (Finset.range s₀).finite_toSet.subset fun x hx => ?_
  rcases Part.dom_iff_mem.mp hx with ⟨y, hy⟩
  exact Finset.mem_range.mpr (hmem_bound hy).2

/-! ### The Rice–Shapiro Theorem (1956) -/

/-- **Rice–Shapiro Theorem (1956)**:
For any class `𝒞 : Set (ℕ →. ℕ)`, the extensional index set `{c : Code | c.eval ∈ 𝒞}` is
recursively enumerable if and only if:
1. every partial computable function `f` belongs to `𝒞` iff it extends some finite partial
   function `finitePartFun l ∈ 𝒞`, and
2. the set `{l : List (ℕ × ℕ) | finitePartFun l ∈ 𝒞}` of finite partial functions in `𝒞`
   is recursively enumerable. -/
theorem rice_shapiro (𝒞 : Set (ℕ →. ℕ)) :
    REPred (fun c : Code => c.eval ∈ 𝒞) ↔
      (∀ f : ℕ →. ℕ, Nat.Partrec f →
        (f ∈ 𝒞 ↔ ∃ l : List (ℕ × ℕ), PartFunSub (finitePartFun l) f ∧ finitePartFun l ∈ 𝒞)) ∧
      REPred (fun l : List (ℕ × ℕ) => finitePartFun l ∈ 𝒞) := by
  constructor
  · intro hRE
    -- Part 1: `{l | finitePartFun l ∈ 𝒞}` is r.e. via effective coding of `finitePartFun`.
    have hfin_partrec : Partrec (fun p : List (ℕ × ℕ) × ℕ => finitePartFun p.1 p.2) :=
      Computable.ofOption (computable_listLookup_rs.comp (Computable.pair Computable.snd Computable.fst))
    rcases exists_code_param hfin_partrec with ⟨codeOfList, hcode_comp, hcode_eq⟩
    have hRE_fin : REPred (fun l : List (ℕ × ℕ) => finitePartFun l ∈ 𝒞) := by
      refine (rePred_comp_computable (q := fun c : Code => c.eval ∈ 𝒞) hRE hcode_comp).of_eq fun l => ?_
      have heq : (codeOfList l).eval = finitePartFun l := funext (hcode_eq l)
      rw [heq]
      rfl
    refine ⟨fun f hf => ⟨?_, ?_⟩, hRE_fin⟩
    · -- Part 2 (Compactness): `f ∈ 𝒞 → ∃ l, PartFunSub (finitePartFun l) f ∧ finitePartFun l ∈ 𝒞`.
      intro hfC
      by_contra hno
      push Not at hno
      rcases Code.exists_code.mp hf with ⟨cf, hcf⟩
      rcases exists_code_param (partrec_compactFun cf) with ⟨r, hr_comp, hr_eq⟩
      have hred : ∀ c : Code, ¬ (c.eval 0).Dom ↔ (r c).eval ∈ 𝒞 := by
        intro c
        have hreq : (r c).eval = compactFun cf c := funext (hr_eq c)
        rw [hreq]
        constructor
        · intro hnd
          rw [compactFun_eq_of_not_dom hnd, hcf]
          exact hfC
        · intro hmem hd
          rcases compactFun_sub_and_finite_of_dom (cf := cf) hd with ⟨hsub, hfin⟩
          rcases exists_finitePartFun_eq hfin with ⟨l, hl⟩
          rw [← hl, hcf] at hsub
          rw [← hl] at hmem
          exact hno l hsub hmem
      have hnot_halt_re : REPred (fun c : Code => ¬ (c.eval 0).Dom) :=
        (rePred_comp_computable (q := fun c : Code => c.eval ∈ 𝒞) hRE hr_comp).of_eq fun c =>
          (hred c).symm
      exact ComputablePred.halting_problem_not_re 0 hnot_halt_re
    · -- Part 3 (Monotonicity): `PartFunSub (finitePartFun l) f ∧ finitePartFun l ∈ 𝒞 → f ∈ 𝒞`.
      rintro ⟨l, hsub, hlC⟩
      by_contra hf_notC
      let monoFun : Code × ℕ →. ℕ := fun p =>
        match List.lookup p.2 l with
        | Option.some y => Part.some y
        | Option.none => (p.1.eval 0).bind fun _ => f p.2
      have hmono_partrec : Partrec monoFun := by
        have hlu : Computable (fun p : Code × ℕ => List.lookup p.2 l) :=
          computable_listLookup_rs.comp (Computable.pair Computable.snd (Computable.const l))
        have hhalt : Partrec (fun p : Code × ℕ => p.1.eval 0) :=
          Code.eval_part.comp Computable.fst (Computable.const 0)
        have hfp : Partrec₂ (fun (p : Code × ℕ) (_ : ℕ) => f p.2) :=
          Partrec.to₂ ((Partrec.nat_iff.mpr hf).comp (Computable.snd.comp Computable.fst))
        have hnone : Partrec (fun p : Code × ℕ => (p.1.eval 0).bind fun _ => f p.2) :=
          Partrec.bind hhalt hfp
        have hcond : Computable (fun p : Code × ℕ => (List.lookup p.2 l).isSome) :=
          (Primrec.option_isSome.to_comp.comp hlu).of_eq fun _ => rfl
        have hget : Computable (fun p : Code × ℕ => (List.lookup p.2 l).getD 0) :=
          Computable.option_getD hlu (Computable.const 0)
        have hbranch := Partrec.cond hcond (Partrec.some.comp hget) hnone
        refine hbranch.of_eq fun p => ?_
        unfold monoFun
        cases List.lookup p.2 l <;> simp
      rcases exists_code_param hmono_partrec with ⟨r, hr_comp, hr_eq⟩
      have hred : ∀ c : Code, ¬ (c.eval 0).Dom ↔ (r c).eval ∈ 𝒞 := by
        intro c
        have hreq : (r c).eval = fun x => monoFun (c, x) := funext (hr_eq c)
        rw [hreq]
        by_cases hd : (c.eval 0).Dom
        · have heq : (fun x => monoFun (c, x)) = f := by
            funext x
            unfold monoFun
            cases hlu : List.lookup x l with
            | none =>
              ext y
              simp only [Part.mem_bind_iff]
              exact ⟨fun ⟨_, _, hy⟩ => hy, fun hy =>
                let ⟨v, hv⟩ := Part.dom_iff_mem.mp hd
                ⟨v, hv, hy⟩⟩
            | some y =>
              have hy_fin : y ∈ finitePartFun l x := by simp [finitePartFun, hlu]
              have hy_f : y ∈ f x := hsub x y hy_fin
              ext z
              simp only [Part.mem_some_iff]
              exact ⟨fun hz => hz ▸ hy_f, fun hz => Part.mem_unique hz hy_f⟩
          rw [heq]
          exact ⟨fun hnd => (hnd hd).elim, fun hfC => (hf_notC hfC).elim⟩
        · have heq : (fun x => monoFun (c, x)) = finitePartFun l := by
            funext x
            unfold monoFun finitePartFun
            cases hlu : List.lookup x l with
            | none =>
              ext y
              simp only [Part.mem_bind_iff, Part.mem_coe, Option.mem_def, reduceCtorEq, iff_false,
                not_exists]
              rintro v ⟨hv, _⟩
              exact hd (Part.dom_iff_mem.mpr ⟨v, hv⟩)
            | some y =>
              ext z
              simp
          rw [heq]
          exact ⟨fun _ => hlC, fun _ => hd⟩
      have hnot_halt_re : REPred (fun c : Code => ¬ (c.eval 0).Dom) :=
        (rePred_comp_computable (q := fun c : Code => c.eval ∈ 𝒞) hRE hr_comp).of_eq fun c =>
          (hred c).symm
      exact ComputablePred.halting_problem_not_re 0 hnot_halt_re
  · -- Sufficiency: finite characterization + r.e. finite witnesses implies r.e. index set.
    rintro ⟨hchar, hRE_fin⟩
    have hRE_nat : REPred (fun k : ℕ => finitePartFun (ofNat (List (ℕ × ℕ)) k) ∈ 𝒞) :=
      rePred_comp_computable (q := fun l : List (ℕ × ℕ) => finitePartFun l ∈ 𝒞) hRE_fin
        (Computable.ofNat (List (ℕ × ℕ)))
    rcases rePred_iff_exists_partrec_nat.mp hRE_nat with ⟨fW, hfW, hW_iff⟩
    rcases Code.exists_code.mp hfW with ⟨cW, hcW⟩
    let test : Code → ℕ → Bool := fun c p =>
      let lCode := (Nat.unpair p).1
      let st := (Nat.unpair p).2
      let s := (Nat.unpair st).1
      let t := (Nat.unpair st).2
      let l := ofNat (List (ℕ × ℕ)) lCode
      decide (∀ q ∈ l, Code.evaln s c q.1 = List.lookup q.1 l) &&
        (Code.evaln t cW lCode).isSome
    have htest : Computable₂ test := by
      have hc : Computable (fun q : Code × ℕ => q.1) := Computable.fst
      have hp : Computable (fun q : Code × ℕ => q.2) := Computable.snd
      have hlCode : Computable (fun q : Code × ℕ => (Nat.unpair q.2).1) :=
        Computable.fst.comp (Computable.unpair.comp hp)
      have hst : Computable (fun q : Code × ℕ => (Nat.unpair q.2).2) :=
        Computable.snd.comp (Computable.unpair.comp hp)
      have hs : Computable (fun q : Code × ℕ => (Nat.unpair (Nat.unpair q.2).2).1) :=
        Computable.fst.comp (Computable.unpair.comp hst)
      have ht : Computable (fun q : Code × ℕ => (Nat.unpair (Nat.unpair q.2).2).2) :=
        Computable.snd.comp (Computable.unpair.comp hst)
      have hl : Computable (fun q : Code × ℕ => ofNat (List (ℕ × ℕ)) (Nat.unpair q.2).1) :=
        (Computable.ofNat (List (ℕ × ℕ))).comp hlCode
      have hchk : Computable (fun q : Code × ℕ =>
          decide (∀ r ∈ ofNat (List (ℕ × ℕ)) (Nat.unpair q.2).1,
            Code.evaln (Nat.unpair (Nat.unpair q.2).2).1 q.1 r.1 =
              List.lookup r.1 (ofNat (List (ℕ × ℕ)) (Nat.unpair q.2).1))) :=
        (primrec_checkFiniteSub.to_comp.comp
          (Computable.pair (Computable.pair hs hc) hl)).of_eq fun _ => rfl
      have hevW : Computable (fun q : Code × ℕ =>
          Code.evaln (Nat.unpair (Nat.unpair q.2).2).2 cW (Nat.unpair q.2).1) :=
        (Code.primrec_evaln.to_comp.comp
          (Computable.pair (Computable.pair ht (Computable.const cW)) hlCode)).of_eq fun _ => rfl
      have hW : Computable (fun q : Code × ℕ =>
          (Code.evaln (Nat.unpair (Nat.unpair q.2).2).2 cW (Nat.unpair q.2).1).isSome) :=
        (Primrec.option_isSome.to_comp.comp hevW).of_eq fun _ => rfl
      exact Computable₂.mk (((Primrec₂.to_comp Primrec.and).comp hchk hW).of_eq fun _ => rfl)
    refine (rePred_of_exists_computable_bool htest).of_eq fun c => ?_
    have hc_partrec : Nat.Partrec c.eval := Code.exists_code.mpr ⟨c, rfl⟩
    rw [hchar c.eval hc_partrec]
    constructor
    · rintro ⟨p, hp⟩
      dsimp only [test] at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨hchk, hWsome⟩
      rcases Option.isSome_iff_exists.mp hWsome with ⟨v, hv⟩
      have hdom : (fW (Nat.unpair p).1).Dom := by
        rw [← hcW]
        exact Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound (Option.mem_def.mpr hv)⟩
      have hlC : finitePartFun (ofNat (List (ℕ × ℕ)) (Nat.unpair p).1) ∈ 𝒞 :=
        (hW_iff _).mpr hdom
      exact ⟨ofNat (List (ℕ × ℕ)) (Nat.unpair p).1,
        (partFunSub_finitePartFun_iff_exists_evaln _ c).mpr ⟨_, hchk⟩, hlC⟩
    · rintro ⟨l, hsub, hlC⟩
      rcases (partFunSub_finitePartFun_iff_exists_evaln l c).mp hsub with ⟨s, hs⟩
      have hdom : (fW (Encodable.encode l)).Dom := by
        refine (hW_iff (Encodable.encode l)).mp ?_
        simpa using hlC
      rw [← hcW] at hdom
      rcases Part.dom_iff_mem.mp hdom with ⟨v, hv⟩
      rcases Code.evaln_complete.mp hv with ⟨t, ht⟩
      refine ⟨Nat.pair (Encodable.encode l) (Nat.pair s t), ?_⟩
      dsimp only [test]
      simp only [Nat.unpair_pair, Denumerable.ofNat_encode, Bool.and_eq_true, decide_eq_true_eq,
        Option.mem_def.mp ht, Option.isSome_some, and_true]
      exact hs

/-- Semantic formulation of the Rice–Shapiro Theorem quantifying over all finite-domain
partial functions `θ : ℕ →. ℕ`. -/
theorem rice_shapiro_semantic (𝒞 : Set (ℕ →. ℕ)) :
    REPred (fun c : Code => c.eval ∈ 𝒞) ↔
      (∀ f : ℕ →. ℕ, Nat.Partrec f →
        (f ∈ 𝒞 ↔ ∃ θ : ℕ →. ℕ, IsFinitePartFun θ ∧ PartFunSub θ f ∧ θ ∈ 𝒞)) ∧
      REPred (fun l : List (ℕ × ℕ) => finitePartFun l ∈ 𝒞) := by
  rw [rice_shapiro 𝒞]
  refine and_congr_left fun _ => forall₂_congr fun f _ => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨l, hsub, hlC⟩
    exact ⟨finitePartFun l, isFinitePartFun_finitePartFun l, hsub, hlC⟩
  · rintro ⟨θ, hfin, hsub, hθC⟩
    rcases exists_finitePartFun_eq hfin with ⟨l, rfl⟩
    exact ⟨l, hsub, hθC⟩

/-- Rice–Shapiro Theorem stated for natural-number Gödel indices via `Denumerable.ofNat`. -/
theorem rice_shapiro_nat (𝒞 : Set (ℕ →. ℕ)) :
    REPred (fun e : ℕ => (ofNat Code e).eval ∈ 𝒞) ↔
      (∀ f : ℕ →. ℕ, Nat.Partrec f →
        (f ∈ 𝒞 ↔ ∃ θ : ℕ →. ℕ, IsFinitePartFun θ ∧ PartFunSub θ f ∧ θ ∈ 𝒞)) ∧
      REPred (fun l : List (ℕ × ℕ) => finitePartFun l ∈ 𝒞) := by
  have heq : REPred (fun e : ℕ => (ofNat Code e).eval ∈ 𝒞) ↔
      REPred (fun c : Code => c.eval ∈ 𝒞) := by
    constructor
    · intro h
      exact (rePred_comp_computable (q := fun e : ℕ => (ofNat Code e).eval ∈ 𝒞) h
        Computable.encode).of_eq fun c => by simp
    · intro h
      exact rePred_comp_computable (q := fun c : Code => c.eval ∈ 𝒞) h (Computable.ofNat Code)
  rw [heq, rice_shapiro_semantic]

/-! ### Monotonicity and Compactness Corollaries -/

/-- **Monotonicity corollary of Rice–Shapiro**: every r.e. index set is upward-closed on
partial computable functions under graph extension `PartFunSub`. -/
theorem rice_shapiro_mono {𝒞 : Set (ℕ →. ℕ)} (hRE : REPred (fun c : Code => c.eval ∈ 𝒞))
    {f g : ℕ →. ℕ} (hf : Nat.Partrec f) (hg : Nat.Partrec g)
    (hfg : PartFunSub f g) (hfC : f ∈ 𝒞) : g ∈ 𝒞 := by
  have hchar := ((rice_shapiro_semantic 𝒞).mp hRE).1
  rcases (hchar f hf).mp hfC with ⟨θ, hfin, hθf, hθC⟩
  exact (hchar g hg).mpr ⟨θ, hfin, hθf.trans hfg, hθC⟩

/-- **Compactness corollary of Rice–Shapiro**: every partial computable function in an r.e.
index set extends a finite partial function already in that class. -/
theorem rice_shapiro_compact {𝒞 : Set (ℕ →. ℕ)} (hRE : REPred (fun c : Code => c.eval ∈ 𝒞))
    {f : ℕ →. ℕ} (hf : Nat.Partrec f) (hfC : f ∈ 𝒞) :
    ∃ θ : ℕ →. ℕ, IsFinitePartFun θ ∧ PartFunSub θ f ∧ θ ∈ 𝒞 :=
  (((rice_shapiro_semantic 𝒞).mp hRE).1 f hf).mp hfC

/-! ### Concrete Non-R.E. Index Set Applications -/

/-- The totality index set `Tot = {c | ∀ x, (c.eval x).Dom}` is not recursively enumerable. -/
theorem not_rePred_tot : ¬ REPred (fun c : Code => ∀ x, (c.eval x).Dom) := by
  intro hRE
  let 𝒞 : Set (ℕ →. ℕ) := {f | ∀ x, (f x).Dom}
  have hzero : (fun _ : ℕ => Part.some 0) ∈ 𝒞 := fun _ => Part.some_dom 0
  rcases rice_shapiro_compact (𝒞 := 𝒞) hRE Nat.Partrec.zero hzero with ⟨θ, hfin, _, hθC⟩
  have huniv : {x : ℕ | (θ x).Dom} = Set.univ := Set.eq_univ_of_forall hθC
  rw [IsFinitePartFun, huniv] at hfin
  let F : Finset ℕ := hfin.toFinset
  have hsub : Finset.range (F.card + 1) ⊆ F := fun x _ => hfin.mem_toFinset.mpr trivial
  have hle := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  omega

/-- The non-totality index set `{c | ¬ ∀ x, (c.eval x).Dom}` is not recursively enumerable
(hence `Tot` is neither r.e. nor co-r.e.). -/
theorem not_rePred_not_tot : ¬ REPred (fun c : Code => ¬ ∀ x, (c.eval x).Dom) := by
  intro hRE
  let 𝒞 : Set (ℕ →. ℕ) := {f | ¬ ∀ x, (f x).Dom}
  have hnone : (fun _ : ℕ => (Part.none : Part ℕ)) ∈ 𝒞 := fun h => Part.not_none_dom (h 0)
  have hzero_mem : (fun _ : ℕ => Part.some 0) ∈ 𝒞 :=
    rice_shapiro_mono (𝒞 := 𝒞) hRE Nat.Partrec.none Nat.Partrec.zero (partFunSub_none _) hnone
  exact hzero_mem fun _ => Part.some_dom 0

/-- The emptiness index set `{c | ∀ x, ¬ (c.eval x).Dom}` is not recursively enumerable. -/
theorem not_rePred_empty : ¬ REPred (fun c : Code => ∀ x, ¬ (c.eval x).Dom) := by
  intro hRE
  let 𝒞 : Set (ℕ →. ℕ) := {f | ∀ x, ¬ (f x).Dom}
  have hnone : (fun _ : ℕ => (Part.none : Part ℕ)) ∈ 𝒞 := fun _ => Part.not_none_dom
  have hzero_mem : (fun _ : ℕ => Part.some 0) ∈ 𝒞 :=
    rice_shapiro_mono (𝒞 := 𝒞) hRE Nat.Partrec.none Nat.Partrec.zero (partFunSub_none _) hnone
  exact hzero_mem 0 (Part.some_dom 0)

/-- The finite-domain index set `Fin = {c | Set.Finite {x | (c.eval x).Dom}}` is not r.e. -/
theorem not_rePred_finDom : ¬ REPred (fun c : Code => Set.Finite {x | (c.eval x).Dom}) := by
  intro hRE
  let 𝒞 : Set (ℕ →. ℕ) := {f | Set.Finite {x | (f x).Dom}}
  have hnone : (fun _ : ℕ => (Part.none : Part ℕ)) ∈ 𝒞 := by
    change Set.Finite {x : ℕ | (Part.none : Part ℕ).Dom}
    have heq : {x : ℕ | (Part.none : Part ℕ).Dom} = ∅ := by
      ext x
      simp
    rw [heq]
    exact Set.finite_empty
  have hzero_mem : (fun _ : ℕ => Part.some 0) ∈ 𝒞 :=
    rice_shapiro_mono (𝒞 := 𝒞) hRE Nat.Partrec.none Nat.Partrec.zero (partFunSub_none _) hnone
  have hzero_fin : Set.Finite {x : ℕ | (Part.some 0 : Part ℕ).Dom} := hzero_mem
  let F : Finset ℕ := hzero_fin.toFinset
  have hle := Finset.card_le_card (show Finset.range (F.card + 1) ⊆ F from
    fun x _ => hzero_fin.mem_toFinset.mpr (Part.some_dom 0))
  rw [Finset.card_range] at hle
  omega

/-- The infinite-domain index set `Inf = {c | Set.Infinite {x | (c.eval x).Dom}}` is not r.e. -/
theorem not_rePred_infDom : ¬ REPred (fun c : Code => Set.Infinite {x | (c.eval x).Dom}) := by
  intro hRE
  let 𝒞 : Set (ℕ →. ℕ) := {f | Set.Infinite {x | (f x).Dom}}
  have hzero : (fun _ : ℕ => Part.some 0) ∈ 𝒞 := by
    intro hfin
    let F : Finset ℕ := hfin.toFinset
    have hle := Finset.card_le_card (show Finset.range (F.card + 1) ⊆ F from
      fun x _ => hfin.mem_toFinset.mpr (Part.some_dom 0))
    rw [Finset.card_range] at hle
    omega
  rcases rice_shapiro_compact (𝒞 := 𝒞) hRE Nat.Partrec.zero hzero with ⟨θ, hfin, _, hθC⟩
  exact hθC hfin

end TruthMines.Core.Computability.MyhillAndCreativeSets
