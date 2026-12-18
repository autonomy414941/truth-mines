module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Pruned trees, Gale-Stewart closed determinacy, and k-coverings -/

@[expose] public noncomputable section

open scoped Classical
open Set Filter Topology

namespace TruthMines.Martin

/-- Reversed length-`n` prefix of an infinite play: `takeRev (n + 1) x = x n :: takeRev n x`. -/
def takeRev {A : Type} : ℕ → (ℕ → A) → List A
  | 0, _ => []
  | n + 1, x => x n :: takeRev n x

@[simp] theorem takeRev_zero {A : Type} (x : ℕ → A) : takeRev 0 x = [] := rfl

@[simp] theorem takeRev_succ {A : Type} (n : ℕ) (x : ℕ → A) :
    takeRev (n + 1) x = x n :: takeRev n x := rfl

@[simp] theorem takeRev_length {A : Type} (n : ℕ) (x : ℕ → A) :
    (takeRev n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem takeRev_suffix {A : Type} {m n : ℕ} (h : m ≤ n) (x : ℕ → A) :
    takeRev m x <:+ takeRev n x := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; exact List.suffix_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact List.suffix_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (List.suffix_cons _ _)

theorem takeRev_eq_iff {A : Type} {n : ℕ} {x y : ℕ → A} :
    takeRev n x = takeRev n y ↔ ∀ i < n, x i = y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h i hi
      simp only [takeRev_succ, List.cons.injEq] at h
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
      · exact h.1
      · exact (ih.mp h.2) i hlt
    · intro h
      simp only [takeRev_succ, List.cons.injEq]
      exact ⟨h n (Nat.lt_succ_self n), ih.mpr fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem takeRev_map {A B : Type} (f : A → B) (n : ℕ) (x : ℕ → A) :
    (takeRev n x).map f = takeRev n (f ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [takeRev_succ, ih]

/-- Extract the `i`-th move (0-indexed from the start) of a reversed history `u`. -/
def moveAt {A : Type} (u : List A) (i : ℕ) : Option A :=
  if h : i < u.length then some (u.get ⟨u.length - 1 - i, by omega⟩) else none

theorem moveAt_takeRev {A : Type} (n : ℕ) (x : ℕ → A) {i : ℕ} (hi : i < n) :
    moveAt (takeRev n x) i = some (x i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [moveAt, takeRev_length, hi, ↓reduceDIte]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · simp [takeRev_succ]
    · have hsub : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      have hget : (takeRev (n + 1) x).get ⟨n + 1 - 1 - i, by simp⟩ =
          (takeRev n x).get ⟨n - 1 - i, by simp; omega⟩ := by
        simp only [takeRev_succ, List.get_eq_getElem]
        have : (x n :: takeRev n x)[n + 1 - 1 - i]'(by simp) =
            (x n :: takeRev n x)[(n - 1 - i) + 1]'(by simp; omega) := by congr 1
        rw [this, List.getElem_cons_succ]
      rw [hget]
      have hih := ih hlt
      simp only [moveAt, takeRev_length, hlt, ↓reduceDIte, Option.some.injEq] at hih
      exact congrArg some hih

theorem takeRev_drop {A : Type} (m k : ℕ) (x : ℕ → A) :
    (takeRev (m + k) x).drop m = takeRev k x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by omega, takeRev_succ, List.drop_succ_cons]
    exact ih

theorem takeRev_eq_of_suffix {A : Type} {u : List A} {n : ℕ} {x : ℕ → A}
    (h : u <:+ takeRev n x) : takeRev u.length x = u := by
  obtain ⟨d, hd⟩ := h
  have hlen : d.length + u.length = n := by
    have := congrArg List.length hd
    simpa [List.length_append, takeRev_length] using this
  have hdrop := congrArg (List.drop d.length) hd
  rw [List.drop_left, ← hlen, takeRev_drop] at hdrop
  exact hdrop.symm

theorem suffix_iff_drop {A : Type} {u v : List A} :
    u <:+ v ↔ u.length ≤ v.length ∧ v.drop (v.length - u.length) = u := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨by simp, ?_⟩
    simp [List.length_append]
  · rintro ⟨hle, hdrop⟩
    refine ⟨v.take (v.length - u.length), ?_⟩
    have h := List.take_append_drop (v.length - u.length) v
    rwa [hdrop] at h

theorem eq_of_suffix_same_length {A : Type} {u v w : List A}
    (hu : u <:+ w) (hv : v <:+ w) (hlen : u.length = v.length) : u = v := by
  rw [suffix_iff_drop] at hu hv
  rw [← hu.2, ← hv.2, hlen]

theorem suffix_cons_unique {A : Type} {a b : A} {u v : List A}
    (ha : (a :: u) <:+ v) (hb : (b :: u) <:+ v) : a = b := by
  have heq := eq_of_suffix_same_length ha hb (by simp)
  exact (List.cons.inj heq).1

/-- A pruned tree of reversed finite plays on alphabet `A`. -/
structure PrunedTree (A : Type) where
  mem : List A → Prop
  root : mem []
  prefix_closed : ∀ a s, mem (a :: s) → mem s
  pruned : ∀ s, mem s → ∃ a, mem (a :: s)

theorem PrunedTree.nonempty_alpha {A : Type} (T : PrunedTree A) : Nonempty A :=
  let ⟨a, _⟩ := T.pruned [] T.root
  ⟨a⟩

theorem PrunedTree.mem_of_suffix {A : Type} (T : PrunedTree A) {u v : List A}
    (hs : u <:+ v) (hv : T.mem v) : T.mem u := by
  obtain ⟨d, rfl⟩ := hs
  induction d with
  | nil => exact hv
  | cons a d ih => exact ih (T.prefix_closed a (d ++ u) hv)

/-- Infinite plays through a pruned tree `T`. -/
abbrev Body {A : Type} (T : PrunedTree A) : Type :=
  {x : ℕ → A // ∀ n, T.mem (takeRev n x)}

/-- Product discrete topology on `Body T`. -/
@[instance_reducible]
def bodyTop {A : Type} (T : PrunedTree A) : TopologicalSpace (Body T) :=
  letI : TopologicalSpace A := ⊥
  inferInstanceAs (TopologicalSpace {x : ℕ → A // ∀ n, T.mem (takeRev n x)})

theorem continuous_body_eval {A : Type} (T : PrunedTree A) (n : ℕ) :
    @Continuous (Body T) A (bodyTop T) ⊥ (fun x => x.val n) := by
  let : TopologicalSpace A := ⊥
  exact (continuous_apply n).comp continuous_subtype_val

/-- Cylinder set determined by a reversed finite history `u`. -/
def cyl {A : Type} (T : PrunedTree A) (u : List A) : Set (Body T) :=
  {x | takeRev u.length x.val = u}

theorem isClopen_cyl {A : Type} (T : PrunedTree A) (u : List A) :
    @IsClopen (Body T) (bodyTop T) (cyl T u) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let : TopologicalSpace (Body T) := bodyTop T
  have heq : cyl T u =
      ⋂ i : Fin u.length, {x : Body T | some (x.val i.val) = moveAt u i.val} := by
    ext x
    simp only [cyl, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i
      have hi : i.val < u.length := i.isLt
      rw [← moveAt_takeRev u.length x.val hi, h]
    · intro h
      have hlen : (takeRev u.length x.val).length = u.length := takeRev_length _ _
      apply List.ext_getElem hlen
      intro j hj1 hj2
      have hk := h ⟨u.length - 1 - j, by omega⟩
      have hmove : moveAt u (u.length - 1 - j) = some (u[j]'hj2) := by
        simp only [moveAt, show u.length - 1 - j < u.length by omega, ↓reduceDIte]
        congr 1
        simp only [List.get_eq_getElem]
        congr 1
        omega
      rw [hmove, Option.some.injEq] at hk
      have hmv := moveAt_takeRev u.length x.val (show u.length - 1 - j < u.length by omega)
      simp only [moveAt, takeRev_length, show u.length - 1 - j < u.length by omega,
        ↓reduceDIte, Option.some.injEq] at hmv
      have hidx : (takeRev u.length x.val)[j]'hj1 = x.val (u.length - 1 - j) := by
        simpa [List.get_eq_getElem, show u.length - 1 - (u.length - 1 - j) = j by omega] using hmv
      exact hidx.trans hk
  rw [heq]
  apply isClopen_iInter_of_finite
  intro i
  have hcont : Continuous (fun x : Body T => x.val i.val) :=
    continuous_body_eval T i.val
  cases hm : moveAt u i.val with
  | none =>
    have : {x : Body T | some (x.val i.val) = none} = ∅ := by ext x; simp
    rw [this]; exact isClopen_empty
  | some a =>
    have : {x : Body T | some (x.val i.val) = some a} = (fun x : Body T => x.val i.val) ⁻¹' {a} := by
      ext x; simp
    rw [this]
    exact (isClopen_discrete {a}).preimage hcont

theorem isOpen_iff_cyl {A : Type} (T : PrunedTree A) (U : Set (Body T)) :
    @IsOpen (Body T) (bodyTop T) U ↔ ∀ x ∈ U, ∃ n, cyl T (takeRev n x.val) ⊆ U := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let : TopologicalSpace (Body T) := bodyTop T
  constructor
  · intro hU x hx
    change IsOpen[TopologicalSpace.induced Subtype.val inferInstance] U at hU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    rw [isOpen_pi_iff] at hV
    obtain ⟨I, u, hu, hsub⟩ := hV x.val hx
    let n := (I.sup id) + 1
    refine ⟨n, fun y hy => ?_⟩
    apply hsub
    intro i hi
    have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hxy : y.val i = x.val i := by
      rw [cyl, mem_ofPred_eq, takeRev_length] at hy
      exact (takeRev_eq_iff.mp hy) i hin
    rw [hxy]
    exact (hu i hi).2
  · intro h
    have heq : U = ⋃ x : U, cyl T (takeRev (h x.1 x.2).choose x.1.val) := by
      ext y
      simp only [mem_iUnion]
      constructor
      · intro hy
        exact ⟨⟨y, hy⟩, by simp [cyl]⟩
      · rintro ⟨⟨x, hx⟩, hy⟩
        exact (h x hx).choose_spec hy
    rw [heq]
    exact isOpen_iUnion fun x => (isClopen_cyl T _).isOpen

/-- Subtree characterization of closed sets in `Body T`. -/
theorem isClosed_iff_subtree {A : Type} (T : PrunedTree A) (F : Set (Body T)) :
    @IsClosed (Body T) (bodyTop T) F ↔
      ∃ S : List A → Prop, (∀ a s, S (a :: s) → S s) ∧
        ∀ x : Body T, x ∈ F ↔ ∀ n, S (takeRev n x.val) := by
  let : TopologicalSpace (Body T) := bodyTop T
  constructor
  · intro hF
    refine ⟨fun u => ∃ x ∈ F, takeRev u.length x.val = u, ?_, ?_⟩
    · rintro a s ⟨x, hx, heq⟩
      refine ⟨x, hx, ?_⟩
      simp only [List.length_cons, takeRev_succ, List.cons.injEq] at heq
      exact heq.2
    · intro x
      constructor
      · intro hx n
        exact ⟨x, hx, by simp⟩
      · intro hall
        by_contra hnx
        have hopen : IsOpen Fᶜ := hF.isOpen_compl
        obtain ⟨n, hn⟩ := (isOpen_iff_cyl T Fᶜ).mp hopen x hnx
        obtain ⟨y, hyF, hyEq⟩ := hall n
        rw [takeRev_length] at hyEq
        exact hn (show y ∈ cyl T (takeRev n x.val) by simpa [cyl] using hyEq) hyF
  · rintro ⟨S, _, hS⟩
    rw [← isOpen_compl_iff, isOpen_iff_cyl]
    intro x hx
    have hnot : ¬ ∀ n, S (takeRev n x.val) := fun h => hx ((hS x).mpr h)
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    refine ⟨n, fun y hy hyF => ?_⟩
    rw [cyl, mem_ofPred_eq, takeRev_length] at hy
    have := (hS y).mp hyF n
    rw [hy] at this
    exact hn this

/-- Deterministic strategy for Player I (moves at even lengths). -/
structure StratI {A : Type} (T : PrunedTree A) where
  play : List A → A
  legal : ∀ s, T.mem s → s.length % 2 = 0 → T.mem (play s :: s)

/-- Deterministic strategy for Player II (moves at odd lengths). -/
structure StratII {A : Type} (T : PrunedTree A) where
  play : List A → A
  legal : ∀ s, T.mem s → s.length % 2 = 1 → T.mem (play s :: s)

/-- Play `x` is consistent with Player I's strategy `σ`. -/
def ConsistentI {A : Type} {T : PrunedTree A} (σ : StratI T) (x : Body T) : Prop :=
  ∀ n, n % 2 = 0 → x.val n = σ.play (takeRev n x.val)

/-- Play `x` is consistent with Player II's strategy `τ`. -/
def ConsistentII {A : Type} {T : PrunedTree A} (τ : StratII T) (x : Body T) : Prop :=
  ∀ n, n % 2 = 1 → x.val n = τ.play (takeRev n x.val)

/-- A game `(T, S)` is determined if one of the two players has a winning strategy. -/
def Determined {A : Type} (T : PrunedTree A) (S : Set (Body T)) : Prop :=
  (∃ σ : StratI T, ∀ x, ConsistentI σ x → x ∈ S) ∨
  (∃ τ : StratII T, ∀ x, ConsistentII τ x → x ∉ S)

/-- Turn predicate: `isTurnII u` is `true` iff it is Player II's turn (odd length). -/
def isTurnII {A : Type} (u : List A) : Bool := decide (u.length % 2 = 1)

theorem isTurnII_eq_false {A : Type} {u : List A} :
    isTurnII u = false ↔ u.length % 2 = 0 := by
  simp [isTurnII]

theorem isTurnII_eq_true {A : Type} {u : List A} :
    isTurnII u = true ↔ u.length % 2 = 1 := by
  simp [isTurnII]

/-- Inductive winning region for the open player (`openPlayer = false` for I, `true` for II)
trying to reach `target` inside a legal-move tree `R`. -/
inductive OpenWins {A : Type} (R target : List A → Prop) (openPlayer : Bool) : List A → Prop
  | here {u} : R u → target u → OpenWins R target openPlayer u
  | move_open {u a} : R u → isTurnII u = openPlayer → R (a :: u) →
      OpenWins R target openPlayer (a :: u) → OpenWins R target openPlayer u
  | move_closed {u} : R u → isTurnII u ≠ openPlayer →
      (∀ a, R (a :: u) → OpenWins R target openPlayer (a :: u)) → OpenWins R target openPlayer u

theorem OpenWins.mem {A : Type} {R target : List A → Prop} {openPlayer : Bool} {u : List A}
    (h : OpenWins R target openPlayer u) : R u := by
  cases h <;> assumption

/-- Local strategy for `openPlayer` inside `R` starting from position `u₀` that forces
every consistent play in `R` to visit `target`. -/
theorem OpenWins.exists_strategy {A : Type} (a₀ : A) {R target : List A → Prop}
    {openPlayer : Bool} {u₀ : List A} (h : OpenWins R target openPlayer u₀) :
    ∃ f : List A → A,
      (∀ v, u₀ <:+ v → R v → isTurnII v = openPlayer →
        (∃ a, R (a :: v)) → R (f v :: v)) ∧
      (∀ x : ℕ → A, (∀ n, u₀.length ≤ n → R (takeRev n x)) →
        takeRev u₀.length x = u₀ →
        (∀ n, u₀.length ≤ n → isTurnII (takeRev n x) = openPlayer →
          x n = f (takeRev n x)) →
        ∃ n, u₀.length ≤ n ∧ target (takeRev n x)) := by
  induction h with
  | @here u hRu htu =>
    refine ⟨fun v => if hv : ∃ a, R (a :: v) then hv.choose else a₀, ?_, ?_⟩
    · intro v _ _ _ hv
      simpa [hv] using hv.choose_spec
    · intro x _ hxu _
      exact ⟨u.length, le_rfl, by rw [hxu]; exact htu⟩
  | @move_open u a hRu hturn hRau _ ih =>
    obtain ⟨f, hf_legal, hf_win⟩ := ih
    let f' : List A → A := fun v =>
      if v = u then a
      else if (a :: u) <:+ v then f v
      else if hv : ∃ b, R (b :: v) then hv.choose else a₀
    refine ⟨f', ?_, ?_⟩
    · intro v huv hRv htv hv
      simp only [f']
      by_cases hvu : v = u
      · subst hvu; simpa using hRau
      · simp only [hvu, ↓reduceIte]
        by_cases hau : (a :: u) <:+ v
        · simp only [hau, ↓reduceIte]; exact hf_legal v hau hRv htv hv
        · simp only [hau, ↓reduceIte]; simpa [hv] using hv.choose_spec
    · intro x hRx hxu hcons
      have hxu' : x u.length = a := by
        have hc := hcons u.length le_rfl (by rw [hxu]; exact hturn)
        rw [hxu] at hc
        simpa [f'] using hc
      have hsucc : takeRev (a :: u).length x = a :: u := by
        simp [takeRev_succ, hxu, hxu']
      have hcons' : ∀ n, (a :: u).length ≤ n → isTurnII (takeRev n x) = openPlayer →
          x n = f (takeRev n x) := by
        intro n hn htn
        have hn_gt : u.length < n := by simp at hn; omega
        have hc := hcons n (Nat.le_of_lt hn_gt) htn
        have hne : takeRev n x ≠ u := by
          intro heq
          have := congrArg List.length heq
          simp at this; omega
        have hsuf : (a :: u) <:+ takeRev n x := by
          rw [← hsucc]; exact takeRev_suffix hn x
        simpa [f', hne, hsuf] using hc
      obtain ⟨n, hn, htn⟩ := hf_win x (fun n hn => hRx n (by simp at hn; omega)) hsucc hcons'
      exact ⟨n, by simp at hn; omega, htn⟩
  | @move_closed u hRu hturn hall ih =>
    let g : ∀ a, R (a :: u) → List A → A := fun a ha => (ih a ha).choose
    have hg_legal : ∀ a (ha : R (a :: u)) v, (a :: u) <:+ v → R v → isTurnII v = openPlayer →
        (∃ b, R (b :: v)) → R (g a ha v :: v) :=
      fun a ha => (ih a ha).choose_spec.1
    have hg_win : ∀ a (ha : R (a :: u)) (x : ℕ → A),
        (∀ n, (a :: u).length ≤ n → R (takeRev n x)) → takeRev (a :: u).length x = a :: u →
        (∀ n, (a :: u).length ≤ n → isTurnII (takeRev n x) = openPlayer →
          x n = g a ha (takeRev n x)) →
        ∃ n, (a :: u).length ≤ n ∧ target (takeRev n x) :=
      fun a ha => (ih a ha).choose_spec.2
    let f' : List A → A := fun v =>
      if h : ∃ a, R (a :: u) ∧ (a :: u) <:+ v then
        g h.choose h.choose_spec.1 v
      else if hv : ∃ b, R (b :: v) then hv.choose else a₀
    refine ⟨f', ?_, ?_⟩
    · intro v huv hRv htv hv
      simp only [f']
      by_cases hex : ∃ a, R (a :: u) ∧ (a :: u) <:+ v
      · simp only [hex, ↓reduceDIte]
        exact hg_legal hex.choose hex.choose_spec.1 v hex.choose_spec.2 hRv htv hv
      · simp only [hex, ↓reduceDIte]; simpa [hv] using hv.choose_spec
    · intro x hRx hxu hcons
      let a := x u.length
      have hsucc : takeRev (a :: u).length x = a :: u := by
        simp [takeRev_succ, hxu, a]
      have hRa : R (a :: u) := by
        have := hRx (u.length + 1) (by omega)
        simpa [takeRev_succ, hxu, a] using this
      have hcons' : ∀ n, (a :: u).length ≤ n → isTurnII (takeRev n x) = openPlayer →
          x n = g a hRa (takeRev n x) := by
        intro n hn htn
        have hc := hcons n (by simp at hn; omega) htn
        have hsuf : (a :: u) <:+ takeRev n x := by
          rw [← hsucc]; exact takeRev_suffix hn x
        have hex : ∃ b, R (b :: u) ∧ (b :: u) <:+ takeRev n x := ⟨a, hRa, hsuf⟩
        have hch : hex.choose = a := suffix_cons_unique hex.choose_spec.2 hsuf
        rw [hc]
        simp only [f', hex, ↓reduceDIte]
        have heqg : ∀ (b : A) (hb : R (b :: u)), b = a →
            g b hb (takeRev n x) = g a hRa (takeRev n x) := by
          rintro b hb rfl; rfl
        exact heqg hex.choose hex.choose_spec.1 hch
      obtain ⟨n, hn, htn⟩ := hg_win a hRa x (fun n hn => hRx n (by simp at hn; omega)) hsucc hcons'
      exact ⟨n, by simp at hn; omega, htn⟩

/-- Gale-Stewart theorem: every closed set in `Body T` is determined. -/
theorem closed_determined {A : Type} (T : PrunedTree A) (F : Set (Body T))
    (hF : @IsClosed (Body T) (bodyTop T) F) : Determined T F := by
  obtain ⟨S, _, hS⟩ := (isClosed_iff_subtree T F).mp hF
  have ⟨a₀⟩ := T.nonempty_alpha
  by_cases hwin : OpenWins T.mem (fun u => ¬ S u) true []
  · right
    obtain ⟨f, hf_legal, hf_win⟩ := hwin.exists_strategy a₀
    refine ⟨⟨f, fun s hs hodd => hf_legal s List.nil_suffix hs (isTurnII_eq_true.mpr hodd) (T.pruned s hs)⟩, ?_⟩
    intro x hcons hxF
    obtain ⟨n, _, hnotS⟩ := hf_win x.val (fun n _ => x.property n) rfl
      (fun n _ htn => hcons n (by simpa using isTurnII_eq_true.mp htn))
    exact hnotS ((hS x).mp hxF n)
  · left
    let Q : List A → Prop := fun u => T.mem u ∧ ¬ OpenWins T.mem (fun v => ¬ S v) true u
    have hQ_step : ∀ u, Q u → u.length % 2 = 0 → ∃ a, Q (a :: u) := by
      intro u ⟨hTu, hnot⟩ heven
      by_contra hall
      push Not at hall
      apply hnot
      refine OpenWins.move_closed hTu (by simp [isTurnII, heven]) fun a hTau => ?_
      by_contra hna
      exact hall a ⟨hTau, hna⟩
    let playI : List A → A := fun s =>
      if h : Q s ∧ s.length % 2 = 0 then (hQ_step s h.1 h.2).choose
      else if hp : T.mem s then (T.pruned s hp).choose else a₀
    have hlegal : ∀ s, T.mem s → s.length % 2 = 0 → T.mem (playI s :: s) := by
      intro s hs heven
      simp only [playI]
      by_cases hq : Q s
      · simp only [hq, heven, and_self, ↓reduceDIte]
        exact (hQ_step s hq heven).choose_spec.1
      · simp only [hq, false_and, ↓reduceDIte, hs]
        exact (T.pruned s hs).choose_spec
    refine ⟨⟨playI, hlegal⟩, ?_⟩
    intro x hcons
    have hQ_all : ∀ n, Q (takeRev n x.val) := by
      intro n
      induction n with
      | zero => exact ⟨T.root, hwin⟩
      | succ n ih =>
        rw [takeRev_succ]
        by_cases heven : n % 2 = 0
        · have hx := hcons n heven
          rw [hx]
          have hlen : (takeRev n x.val).length % 2 = 0 := by simpa using heven
          simp only [playI, ih, hlen, and_self, ↓reduceDIte]
          exact (hQ_step (takeRev n x.val) ih hlen).choose_spec
        · have hodd : (takeRev n x.val).length % 2 = 1 := by simp; omega
          refine ⟨x.property (n + 1), fun hw => ih.2 ?_⟩
          exact OpenWins.move_open ih.1 (isTurnII_eq_true.mpr hodd) (x.property (n + 1)) hw
    rw [hS x]
    intro n
    by_contra hnotS
    exact (hQ_all n).2 (OpenWins.here (hQ_all n).1 hnotS)

/-- A `k`-covering of a pruned tree `T` by a pruned tree `T'`. -/
structure Covering {A' A : Type} (k : ℕ) (T' : PrunedTree A') (T : PrunedTree A) where
  step : A' → A
  mem_map : ∀ u, T'.mem u → T.mem (u.map step)
  bij_inj : ∀ u v, T'.mem u → T'.mem v → u.length ≤ 2 * k → v.length ≤ 2 * k →
    u.map step = v.map step → u = v
  bij_surj : ∀ u, T.mem u → u.length ≤ 2 * k → ∃ u', T'.mem u' ∧ u'.map step = u
  liftI : StratI T' → StratI T
  liftII : StratII T' → StratII T
  causalI : ∀ (σ₁ σ₂ : StratI T') (m : ℕ),
    (∀ v, T'.mem v → v.length ≤ m → v.length % 2 = 0 → σ₁.play v = σ₂.play v) →
    ∀ u, T.mem u → u.length ≤ m → u.length % 2 = 0 → (liftI σ₁).play u = (liftI σ₂).play u
  causalII : ∀ (τ₁ τ₂ : StratII T') (m : ℕ),
    (∀ v, T'.mem v → v.length ≤ m → v.length % 2 = 1 → τ₁.play v = τ₂.play v) →
    ∀ u, T.mem u → u.length ≤ m → u.length % 2 = 1 → (liftII τ₁).play u = (liftII τ₂).play u
  agreeI_le : ∀ (σ' : StratI T') (u' : List A'), T'.mem u' → u'.length < 2 * k →
    u'.length % 2 = 0 → (liftI σ').play (u'.map step) = step (σ'.play u')
  agreeII_le : ∀ (τ' : StratII T') (u' : List A'), T'.mem u' → u'.length < 2 * k →
    u'.length % 2 = 1 → (liftII τ').play (u'.map step) = step (τ'.play u')
  realizeI : ∀ (σ' : StratI T') (x : Body T), ConsistentI (liftI σ') x →
    ∃ x' : Body T', ConsistentI σ' x' ∧ ∀ n, step (x'.val n) = x.val n
  realizeII : ∀ (τ' : StratII T') (x : Body T), ConsistentII (liftII τ') x →
    ∃ x' : Body T', ConsistentII τ' x' ∧ ∀ n, step (x'.val n) = x.val n

/-- Induced map on infinite plays `Body T' → Body T`. -/
def Covering.proj {A' A : Type} {k : ℕ} {T' : PrunedTree A'} {T : PrunedTree A}
    (c : Covering k T' T) (x' : Body T') : Body T :=
  ⟨c.step ∘ x'.val, fun n => by rw [← takeRev_map]; exact c.mem_map _ (x'.property n)⟩

theorem Covering.proj_continuous {A' A : Type} {k : ℕ} {T' : PrunedTree A'} {T : PrunedTree A}
    (c : Covering k T' T) :
    @Continuous (Body T') (Body T) (bodyTop T') (bodyTop T) c.proj := by
  let : TopologicalSpace A' := ⊥
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A' := ⟨rfl⟩
  let : TopologicalSpace (Body T') := bodyTop T'
  let : TopologicalSpace (Body T) := bodyTop T
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  exact continuous_of_discreteTopology.comp (continuous_body_eval T' n)

/-- Determinacy transfers downward across any `k`-covering. -/
theorem Covering.determined_of_preimage {A' A : Type} {k : ℕ} {T' : PrunedTree A'} {T : PrunedTree A}
    (c : Covering k T' T) {S : Set (Body T)} (h : Determined T' (c.proj ⁻¹' S)) :
    Determined T S := by
  rcases h with ⟨σ', hσ'⟩ | ⟨τ', hτ'⟩
  · left
    refine ⟨c.liftI σ', fun x hx => ?_⟩
    obtain ⟨x', hx', heq⟩ := c.realizeI σ' x hx
    have hpx : c.proj x' = x := Subtype.ext (funext heq)
    rw [← hpx]
    exact hσ' x' hx'
  · right
    refine ⟨c.liftII τ', fun x hx => ?_⟩
    obtain ⟨x', hx', heq⟩ := c.realizeII τ' x hx
    have hpx : c.proj x' = x := Subtype.ext (funext heq)
    rw [← hpx]
    exact hτ' x' hx'

/-- Identity covering of a pruned tree. -/
def Covering.id {A : Type} (k : ℕ) (T : PrunedTree A) : Covering k T T where
  step := _root_.id
  mem_map u hu := by simpa using hu
  bij_inj u v _ _ _ _ h := by simpa using h
  bij_surj u hu _ := ⟨u, hu, by simp⟩
  liftI σ := σ
  liftII τ := τ
  causalI _ _ _ h u hu hle hev := h u hu hle hev
  causalII _ _ _ h u hu hle hodd := h u hu hle hodd
  agreeI_le _ _ _ _ _ := by simp
  agreeII_le _ _ _ _ _ := by simp
  realizeI _ x hx := ⟨x, hx, fun _ => rfl⟩
  realizeII _ x hx := ⟨x, hx, fun _ => rfl⟩

/-- Weakening the covering parameter from `k₂` down to `k₁ ≤ k₂`. -/
def Covering.weaken {A' A : Type} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {T' : PrunedTree A'} {T : PrunedTree A}
    (c : Covering k₂ T' T) : Covering k₁ T' T where
  step := c.step
  mem_map := c.mem_map
  bij_inj u v hu hv h1 h2 := c.bij_inj u v hu hv (by omega) (by omega)
  bij_surj u hu h1 := c.bij_surj u hu (by omega)
  liftI := c.liftI
  liftII := c.liftII
  causalI := c.causalI
  causalII := c.causalII
  agreeI_le σ' u' hu' h1 := c.agreeI_le σ' u' hu' (by omega)
  agreeII_le τ' u' hu' h1 := c.agreeII_le τ' u' hu' (by omega)
  realizeI := c.realizeI
  realizeII := c.realizeII

/-- Composition of coverings: if `c₁ : Covering k T₁ T₀` and `c₂ : Covering k T₂ T₁`,
then `c₁.comp c₂ : Covering k T₂ T₀`. -/
def Covering.comp {A₂ A₁ A₀ : Type} {k : ℕ}
    {T₂ : PrunedTree A₂} {T₁ : PrunedTree A₁} {T₀ : PrunedTree A₀}
    (c₁ : Covering k T₁ T₀) (c₂ : Covering k T₂ T₁) : Covering k T₂ T₀ where
  step := c₁.step ∘ c₂.step
  mem_map u hu := by
    rw [← List.map_map]
    exact c₁.mem_map _ (c₂.mem_map u hu)
  bij_inj u v hu hv h1 h2 hmap := by
    rw [← List.map_map, ← List.map_map] at hmap
    have hmid := c₁.bij_inj _ _ (c₂.mem_map u hu) (c₂.mem_map v hv) (by simpa using h1) (by simpa using h2) hmap
    exact c₂.bij_inj u v hu hv h1 h2 hmid
  bij_surj u hu h1 := by
    obtain ⟨u₁, hu₁, heq₁⟩ := c₁.bij_surj u hu h1
    have hlen₁ : u₁.length ≤ 2 * k := by
      have := congrArg List.length heq₁; simp at this; omega
    obtain ⟨u₂, hu₂, heq₂⟩ := c₂.bij_surj u₁ hu₁ hlen₁
    refine ⟨u₂, hu₂, ?_⟩
    rw [← List.map_map, heq₂, heq₁]
  liftI σ₂ := c₁.liftI (c₂.liftI σ₂)
  liftII τ₂ := c₁.liftII (c₂.liftII τ₂)
  causalI σ₁ σ₂ m h u hu hle hev :=
    c₁.causalI (c₂.liftI σ₁) (c₂.liftI σ₂) m (fun v hv hlv hevv => c₂.causalI σ₁ σ₂ m h v hv hlv hevv) u hu hle hev
  causalII τ₁ τ₂ m h u hu hle hodd :=
    c₁.causalII (c₂.liftII τ₁) (c₂.liftII τ₂) m (fun v hv hlv hoddv => c₂.causalII τ₁ τ₂ m h v hv hlv hoddv) u hu hle hodd
  agreeI_le σ₂ u₂ hu₂ hlt hev := by
    rw [← List.map_map]
    have h1 := c₁.agreeI_le (c₂.liftI σ₂) (u₂.map c₂.step) (c₂.mem_map u₂ hu₂) (by simpa using hlt) (by simpa using hev)
    rw [h1, c₂.agreeI_le σ₂ u₂ hu₂ hlt hev]
    rfl
  agreeII_le τ₂ u₂ hu₂ hlt hodd := by
    rw [← List.map_map]
    have h1 := c₁.agreeII_le (c₂.liftII τ₂) (u₂.map c₂.step) (c₂.mem_map u₂ hu₂) (by simpa using hlt) (by simpa using hodd)
    rw [h1, c₂.agreeII_le τ₂ u₂ hu₂ hlt hodd]
    rfl
  realizeI σ₂ x hx := by
    obtain ⟨x₁, hx₁, heq₁⟩ := c₁.realizeI (c₂.liftI σ₂) x hx
    obtain ⟨x₂, hx₂, heq₂⟩ := c₂.realizeI σ₂ x₁ hx₁
    exact ⟨x₂, hx₂, fun n => by simp [heq₂ n, heq₁ n]⟩
  realizeII τ₂ x hx := by
    obtain ⟨x₁, hx₁, heq₁⟩ := c₁.realizeII (c₂.liftII τ₂) x hx
    obtain ⟨x₂, hx₂, heq₂⟩ := c₂.realizeII τ₂ x₁ hx₁
    exact ⟨x₂, hx₂, fun n => by simp [heq₂ n, heq₁ n]⟩

section InverseLimit

variable {A : ℕ → Type} {k : ℕ} {T : ∀ n, PrunedTree (A n)}
  (c : ∀ n, Covering (k + n) (T (n + 1)) (T n))

/-- Composed covering from level `n` down to level `m` (`m ≤ n`) with parameter `k + m`. -/
def chainComp (m : ℕ) : (n : ℕ) → m ≤ n → Covering (k + m) (T n) (T m)
  | 0, h => by
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; exact Covering.id (k + 0) (T 0)
  | n + 1, h =>
    if hle : m ≤ n then
      (chainComp m n hle).comp ((c n).weaken (by omega))
    else by
      have hm : m = n + 1 := by omega
      subst hm; exact Covering.id (k + (n + 1)) (T (n + 1))

theorem chainComp_self (m : ℕ) (h : m ≤ m) :
    chainComp c m m h = Covering.id (k + m) (T m) := by
  cases m with
  | zero => rfl
  | succ n =>
    simp [chainComp]

theorem chainComp_succ (m n : ℕ) (h : m ≤ n) :
    chainComp c m (n + 1) (Nat.le_succ_of_le h) =
      (chainComp c m n h).comp ((c n).weaken (by omega)) := by
  simp [chainComp, h]

theorem chainComp_step_succ (m n : ℕ) (h : m ≤ n) (a : A (n + 1)) :
    (chainComp c m (n + 1) (Nat.le_succ_of_le h)).step a =
      (chainComp c m n h).step ((c n).step a) := by
  rw [chainComp_succ c m n h]; rfl

theorem chainComp_step_left (m n : ℕ) (h : m + 1 ≤ n) (a : A n) :
    (chainComp c m n (by omega)).step a =
      (c m).step ((chainComp c (m + 1) n h).step a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hle : m + 1 ≤ n
    · rw [chainComp_step_succ c m n (by omega), chainComp_step_succ c (m + 1) n hle, ih hle]
    · have heq : n = m := by omega
      subst heq
      rw [chainComp_step_succ c n n le_rfl, chainComp_self c n le_rfl,
        chainComp_self c (n + 1) le_rfl]
      rfl

theorem chainComp_liftI_trans (m n r : ℕ) (hmn : m ≤ n) (hnr : n ≤ r) (σ : StratI (T r)) :
    (chainComp c m r (hmn.trans hnr)).liftI σ =
      (chainComp c m n hmn).liftI ((chainComp c n r hnr).liftI σ) := by
  induction r with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero (hmn.trans hnr)
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnr
    subst hm; subst hn
    simp [chainComp_self, Covering.id]
  | succ r ih =>
    by_cases hle : n ≤ r
    · rw [chainComp_succ c m r (hmn.trans hle), chainComp_succ c n r hle]
      exact ih hle ((c r).liftI σ)
    · have heq : r + 1 = n := by omega
      subst heq
      rw [chainComp_self c (r + 1) le_rfl]
      rfl

theorem chainComp_liftII_trans (m n r : ℕ) (hmn : m ≤ n) (hnr : n ≤ r) (τ : StratII (T r)) :
    (chainComp c m r (hmn.trans hnr)).liftII τ =
      (chainComp c m n hmn).liftII ((chainComp c n r hnr).liftII τ) := by
  induction r with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero (hmn.trans hnr)
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnr
    subst hm; subst hn
    simp [chainComp_self, Covering.id]
  | succ r ih =>
    by_cases hle : n ≤ r
    · rw [chainComp_succ c m r (hmn.trans hle), chainComp_succ c n r hle]
      exact ih hle ((c r).liftII τ)
    · have heq : r + 1 = n := by omega
      subst heq
      rw [chainComp_self c (r + 1) le_rfl]
      rfl

/-- Inverse limit alphabet `∀ n, A n` (stays in `Type 0`). -/
abbrev InvAlpha (A : ℕ → Type) : Type := ∀ n : ℕ, A n

/-- Compatibility predicate defining the inverse limit tree `T_∞`. -/
def invTreeMem (s : List (InvAlpha A)) : Prop :=
  (∀ n, (T n).mem (s.map (· n))) ∧
  (∀ n, (s.map (· (n + 1))).map (c n).step = s.map (· n))

/-- Unique lift of a short position `u ∈ T N` (`u.length ≤ 2 * (k + N)`) up to `InvAlpha A`. -/
def liftUpAt (N : ℕ) (u : List (A N)) (hu : (T N).mem u) (hlen : u.length ≤ 2 * (k + N)) :
    ∀ n : ℕ, {v : List (A n) // (T n).mem v ∧ v.length = u.length} :=
  fun n =>
    if h : n ≤ N then
      ⟨u.map (chainComp c n N h).step, (chainComp c n N h).mem_map u hu, by simp⟩
    else
      have hsurj := (chainComp c N n (by omega)).bij_surj u hu hlen
      ⟨hsurj.choose, hsurj.choose_spec.1, by
        have := congrArg List.length hsurj.choose_spec.2
        simpa using this⟩

theorem liftUpAt_self (N : ℕ) (u : List (A N)) (hu : (T N).mem u) (hlen : u.length ≤ 2 * (k + N)) :
    (liftUpAt c N u hu hlen N).val = u := by
  simp [liftUpAt, chainComp_self, Covering.id]

theorem liftUpAt_compat (N : ℕ) (u : List (A N)) (hu : (T N).mem u) (hlen : u.length ≤ 2 * (k + N))
    (n : ℕ) :
    ((liftUpAt c N u hu hlen (n + 1)).val).map (c n).step = (liftUpAt c N u hu hlen n).val := by
  by_cases h1 : n + 1 ≤ N
  · have h0 : n ≤ N := by omega
    simp only [liftUpAt, h1, h0, ↓reduceDIte, List.map_map]
    apply List.map_congr_left
    intro a _
    exact (chainComp_step_left c n N h1 a).symm
  · by_cases h0 : n ≤ N
    · have hnN : n = N := by omega
      subst hnN
      rw [liftUpAt_self]
      simp only [liftUpAt, Nat.not_succ_le_self, ↓reduceDIte]
      generalize_proofs hle hsurj
      have hstep : (c n).step = (chainComp c n (n + 1) hle).step := by
        funext a
        rw [chainComp_step_succ c n n le_rfl, chainComp_self c n le_rfl]
        rfl
      rw [hstep]
      exact hsurj.choose_spec.2
    · simp only [liftUpAt, h1, h0, ↓reduceDIte]
      have hNn : N ≤ n := by omega
      have hsurj1 := (chainComp c N (n + 1) (Nat.le_succ_of_le hNn)).bij_surj u hu hlen
      have hsurj0 := (chainComp c N n hNn).bij_surj u hu hlen
      apply (chainComp c N n hNn).bij_inj _ _ ((c n).mem_map _ hsurj1.choose_spec.1) hsurj0.choose_spec.1
      · simp only [List.length_map]
        have := congrArg List.length hsurj1.choose_spec.2; simp at this; omega
      · have := congrArg List.length hsurj0.choose_spec.2; simp at this; omega
      · rw [List.map_map]
        have hstep : (chainComp c N n hNn).step ∘ (c n).step =
            (chainComp c N (n + 1) (Nat.le_succ_of_le hNn)).step := by
          funext a; exact (chainComp_step_succ c N n hNn a).symm
        rw [hstep, hsurj1.choose_spec.2, hsurj0.choose_spec.2]

/-- Assemble a compatible family of same-length lists `v n : List (A n)` into `List (InvAlpha A)`. -/
def zipFamily {L : ℕ} (v : ∀ n, {w : List (A n) // w.length = L}) : List (InvAlpha A) :=
  (List.finRange L).map fun i n => (v n).val[i.val]'(by rw [(v n).property]; exact i.isLt)

theorem zipFamily_length {L : ℕ} (v : ∀ n, {w : List (A n) // w.length = L}) :
    (zipFamily v).length = L := by
  dsimp only [zipFamily]
  rw [List.length_map, List.length_finRange]

theorem zipFamily_map {L : ℕ} (v : ∀ n, {w : List (A n) // w.length = L}) (n : ℕ) :
    (zipFamily v).map (· n) = (v n).val := by
  unfold zipFamily
  rw [List.map_map]
  apply List.ext_getElem
  · simp [(v n).property]
  · intro i hi1 hi2
    simp

/-- Inverse limit pruned tree `T_∞`. -/
def invTree : PrunedTree (InvAlpha A) where
  mem := invTreeMem c
  root := ⟨fun n => (T n).root, fun _ => rfl⟩
  prefix_closed a s hs :=
    ⟨fun n => (T n).prefix_closed (a n) (s.map (· n)) (by simpa [List.map_cons] using hs.1 n),
     fun n => by
       have h := hs.2 n
       simp only [List.map_cons, List.cons.injEq] at h
       exact h.2⟩
  pruned s hs := by
    let N := s.length + 1
    have hlen : s.length + 1 ≤ 2 * (k + N) := by omega
    obtain ⟨aN, haN⟩ := (T N).pruned (s.map (· N)) (hs.1 N)
    let u := aN :: s.map (· N)
    have hulen : u.length ≤ 2 * (k + N) := by simp [u]; omega
    let fam := liftUpAt c N u haN hulen
    let s' := zipFamily (L := u.length) (fun n => ⟨(fam n).val, (fam n).property.2⟩)
    have hs'_mem : invTreeMem c s' := by
      refine ⟨fun n => ?_, fun n => ?_⟩
      · rw [zipFamily_map]; exact (fam n).property.1
      · rw [zipFamily_map, zipFamily_map]; exact liftUpAt_compat c N u haN hulen n
    have hs'_len : s'.length = s.length + 1 := by simp [s', zipFamily_length, u]
    cases hs'_eq : s' with
    | nil => simp [hs'_eq] at hs'_len
    | cons a t =>
      have ht_eq : t = s := by
        have hmap_eq : ∀ n, t.map (· n) = s.map (· n) := by
          have hN : t.map (· N) = s.map (· N) := by
            have := zipFamily_map (L := u.length) (fun n => ⟨(fam n).val, (fam n).property.2⟩) N
            rw [show zipFamily _ = s' from rfl, hs'_eq, liftUpAt_self] at this
            simp only [List.map_cons, u, List.cons.injEq] at this
            exact this.2
          intro n
          by_cases hle : n ≤ N
          · have hpush : ∀ d (m : ℕ), (m + d = N) → t.map (· m) = s.map (· m) := by
              intro d
              induction d with
              | zero => intro m hm; subst hm; exact hN
              | succ d ih =>
                intro m hm
                have hnext := ih (m + 1) (by omega)
                have ht_c : (t.map (· (m + 1))).map (c m).step = t.map (· m) := by
                  have h2 := hs'_mem.2 m
                  rw [hs'_eq] at h2
                  simpa using (List.cons.inj h2).2
                rw [← ht_c, hnext, hs.2 m]
            exact hpush (N - n) n (by omega)
          · have hup : ∀ d, t.map (· (N + d)) = s.map (· (N + d)) := by
              intro d
              induction d with
              | zero => simpa using hN
              | succ d ih =>
                rw [← Nat.add_assoc]
                apply (c (N + d)).bij_inj
                · have h1 := hs'_mem.1 (N + d + 1); rw [hs'_eq] at h1
                  exact (T (N + d + 1)).prefix_closed _ _ (by simpa [List.map_cons] using h1)
                · exact hs.1 (N + d + 1)
                · simp only [List.length_map]
                  have : t.length = s.length := by rw [hs'_eq] at hs'_len; simp at hs'_len; exact hs'_len
                  omega
                · simp only [List.length_map]; omega
                · have ht_c : (t.map (· (N + d + 1))).map (c (N + d)).step = t.map (· (N + d)) := by
                    have h2 := hs'_mem.2 (N + d); rw [hs'_eq] at h2
                    simpa using (List.cons.inj h2).2
                  rw [ht_c, ih, ← hs.2 (N + d)]
            have hnm : N + (n - N) = n := by omega
            have h := hup (n - N)
            rwa [hnm] at h
        apply List.ext_getElem
        · have := congrArg List.length (hmap_eq 0); simpa using this
        · intro i hi1 hi2
          funext n
          have h := congrArg (fun l => l[i]?) (hmap_eq n)
          simpa [hi1, hi2] using h
      refine ⟨a, ?_⟩
      rw [← ht_eq, ← hs'_eq]
      exact hs'_mem

/-- Projecting `invTree c` to level `n` is bijective on lengths `≤ 2 * (k + n)`. -/
theorem invTree_bij_inj (n : ℕ) {u v : List (InvAlpha A)}
    (hu : (invTree c).mem u) (hv : (invTree c).mem v)
    (h1 : u.length ≤ 2 * (k + n)) (h2 : v.length ≤ 2 * (k + n))
    (heq : u.map (· n) = v.map (· n)) : u = v := by
  have hall : ∀ m, u.map (· m) = v.map (· m) := by
    intro m
    by_cases hle : m ≤ n
    · have hdown : ∀ d r, r + d = n → u.map (· r) = v.map (· r) := by
        intro d
        induction d with
        | zero => intro r hr; subst hr; exact heq
        | succ d ih =>
          intro r hr
          have hn := ih (r + 1) (by omega)
          rw [← hu.2 r, hn, hv.2 r]
      exact hdown (n - m) m (by omega)
    · have hup : ∀ d, u.map (· (n + d)) = v.map (· (n + d)) := by
        intro d
        induction d with
        | zero => simpa using heq
        | succ d ih =>
          apply (c (n + d)).bij_inj (u.map (· (n + d + 1))) (v.map (· (n + d + 1)))
            (hu.1 _) (hv.1 _) (by simp; omega) (by simp; omega)
          rw [hu.2 (n + d), hv.2 (n + d), ih]
      have hnm : n + (m - n) = m := by omega
      have h := hup (m - n)
      rwa [hnm] at h
  apply List.ext_getElem
  · have := congrArg List.length heq; simpa using this
  · intro i hi1 hi2
    funext m
    have h := congrArg (fun l => l[i]?) (hall m)
    simpa [hi1, hi2] using h

theorem invTree_bij_surj (n : ℕ) {u : List (A n)}
    (hu : (T n).mem u) (hlen : u.length ≤ 2 * (k + n)) :
    ∃ u', (invTree c).mem u' ∧ u'.map (· n) = u := by
  let fam := liftUpAt c n u hu hlen
  let u' := zipFamily (L := u.length) (fun m => ⟨(fam m).val, (fam m).property.2⟩)
  refine ⟨u', ⟨fun m => ?_, fun m => ?_⟩, ?_⟩
  · rw [zipFamily_map]; exact (fam m).property.1
  · rw [zipFamily_map, zipFamily_map]; exact liftUpAt_compat c n u hu hlen m
  · rw [zipFamily_map]; exact liftUpAt_self c n u hu hlen

/-- Push a Player I strategy `σ` on `invTree c` down to a finite-horizon approximation at level `N`. -/
def pushStratIAt (σ : StratI (invTree c)) (N : ℕ) : StratI (T N) where
  play v :=
    if h : (T N).mem v ∧ v.length < 2 * (k + N) then
      let u' := (invTree_bij_surj c N h.1 (by omega)).choose
      (σ.play u') N
    else if hm : (T N).mem v then (T N).pruned v hm |>.choose
    else ((T N).nonempty_alpha).some
  legal v hv heven := by
    split_ifs with h
    · have hsurj := invTree_bij_surj c N h.1 (by omega)
      have hu'_mem := hsurj.choose_spec.1
      have hu'_map := hsurj.choose_spec.2
      have hu'_len : hsurj.choose.length % 2 = 0 := by
        have := congrArg List.length hu'_map; simp only [List.length_map] at this; omega
      have hplay := σ.legal hsurj.choose hu'_mem hu'_len
      have hmemN := hplay.1 N
      simpa [List.map_cons, hu'_map] using hmemN
    · exact ((T N).pruned v hv).choose_spec

/-- Push a Player II strategy `τ` on `invTree c` down to a finite-horizon approximation at level `N`. -/
def pushStratIIAt (τ : StratII (invTree c)) (N : ℕ) : StratII (T N) where
  play v :=
    if h : (T N).mem v ∧ v.length < 2 * (k + N) then
      let u' := (invTree_bij_surj c N h.1 (by omega)).choose
      (τ.play u') N
    else if hm : (T N).mem v then (T N).pruned v hm |>.choose
    else ((T N).nonempty_alpha).some
  legal v hv hodd := by
    split_ifs with h
    · have hsurj := invTree_bij_surj c N h.1 (by omega)
      have hu'_mem := hsurj.choose_spec.1
      have hu'_map := hsurj.choose_spec.2
      have hu'_len : hsurj.choose.length % 2 = 1 := by
        have := congrArg List.length hu'_map; simp only [List.length_map] at this; omega
      have hplay := τ.legal hsurj.choose hu'_mem hu'_len
      have hmemN := hplay.1 N
      simpa [List.map_cons, hu'_map] using hmemN
    · exact ((T N).pruned v hv).choose_spec

theorem pushStratIAt_play_eq (σ : StratI (invTree c)) (N : ℕ) (u' : List (InvAlpha A))
    (hu' : (invTree c).mem u') (hlt : u'.length < 2 * (k + N)) :
    (pushStratIAt c σ N).play (u'.map (· N)) = (σ.play u') N := by
  dsimp only [pushStratIAt]
  split_ifs with h
  · have hsurj := invTree_bij_surj c N h.1 (by omega)
    have heq : hsurj.choose = u' := invTree_bij_inj c N hsurj.choose_spec.1 hu'
      (by have := congrArg List.length hsurj.choose_spec.2; simp at this; omega)
      (by omega) hsurj.choose_spec.2
    rw [heq]
  · exact absurd ⟨hu'.1 N, by simpa using hlt⟩ h
  · exact absurd ⟨hu'.1 N, by simpa using hlt⟩ h

theorem pushStratIIAt_play_eq (τ : StratII (invTree c)) (N : ℕ) (u' : List (InvAlpha A))
    (hu' : (invTree c).mem u') (hlt : u'.length < 2 * (k + N)) :
    (pushStratIIAt c τ N).play (u'.map (· N)) = (τ.play u') N := by
  dsimp only [pushStratIIAt]
  split_ifs with h
  · have hsurj := invTree_bij_surj c N h.1 (by omega)
    have heq : hsurj.choose = u' := invTree_bij_inj c N hsurj.choose_spec.1 hu'
      (by have := congrArg List.length hsurj.choose_spec.2; simp at this; omega)
      (by omega) hsurj.choose_spec.2
    rw [heq]
  · exact absurd ⟨hu'.1 N, by simpa using hlt⟩ h
  · exact absurd ⟨hu'.1 N, by simpa using hlt⟩ h

theorem invTree_map_chainComp {m n : ℕ} (h : m ≤ n) {u' : List (InvAlpha A)}
    (hu' : (invTree c).mem u') :
    (u'.map (· n)).map (chainComp c m n h).step = u'.map (· m) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; simp [chainComp_self, Covering.id]
  | succ n ih =>
    by_cases hle : m ≤ n
    · rw [← ih hle]
      have hstep : (chainComp c m (n + 1) (Nat.le_succ_of_le hle)).step =
          (chainComp c m n hle).step ∘ (c n).step := by
        funext a; exact chainComp_step_succ c m n hle a
      rw [hstep, ← List.map_map, hu'.2 n]
    · have heq : m = n + 1 := by omega
      subst heq; simp [chainComp_self, Covering.id]

theorem invTree_step_chainComp {m n : ℕ} (h : m ≤ n) {a : InvAlpha A} {u' : List (InvAlpha A)}
    (ha : (invTree c).mem (a :: u')) :
    (chainComp c m n h).step (a n) = a m := by
  have hmap := invTree_map_chainComp c h ha
  simp only [List.map_cons, List.cons.injEq] at hmap
  exact hmap.1

/-- Agreement of `pushStratIAt` with `(chainComp c N M h).liftI (pushStratIAt σ M)`
on positions of length `< 2 * (k + N)`. -/
theorem pushStratIAt_agree (σ : StratI (invTree c)) {N M : ℕ} (hNM : N ≤ M) (v : List (A N))
    (hv : (T N).mem v) (hlt : v.length < 2 * (k + N)) (hev : v.length % 2 = 0) :
    ((chainComp c N M hNM).liftI (pushStratIAt c σ M)).play v =
      (pushStratIAt c σ N).play v := by
  obtain ⟨u', hu'_mem, hu'_map⟩ := invTree_bij_surj c N hv (by omega)
  have hu'_len : u'.length = v.length := by
    have := congrArg List.length hu'_map; simpa using this
  have h1 := (chainComp c N M hNM).agreeI_le (pushStratIAt c σ M) (u'.map (· M)) (hu'_mem.1 M)
    (by simp; omega) (by simp; omega)
  rw [invTree_map_chainComp c hNM hu'_mem, hu'_map] at h1
  rw [h1, pushStratIAt_play_eq c σ M u' hu'_mem (by omega),
    ← hu'_map, pushStratIAt_play_eq c σ N u' hu'_mem (by omega)]
  exact invTree_step_chainComp c hNM (σ.legal u' hu'_mem (by omega))

/-- Symmetric agreement lemma for Player II strategies. -/
theorem pushStratIIAt_agree (τ : StratII (invTree c)) {N M : ℕ} (hNM : N ≤ M) (v : List (A N))
    (hv : (T N).mem v) (hlt : v.length < 2 * (k + N)) (hodd : v.length % 2 = 1) :
    ((chainComp c N M hNM).liftII (pushStratIIAt c τ M)).play v =
      (pushStratIIAt c τ N).play v := by
  obtain ⟨u', hu'_mem, hu'_map⟩ := invTree_bij_surj c N hv (by omega)
  have hu'_len : u'.length = v.length := by
    have := congrArg List.length hu'_map; simpa using this
  have h1 := (chainComp c N M hNM).agreeII_le (pushStratIIAt c τ M) (u'.map (· M)) (hu'_mem.1 M)
    (by simp; omega) (by simp; omega)
  rw [invTree_map_chainComp c hNM hu'_mem, hu'_map] at h1
  rw [h1, pushStratIIAt_play_eq c τ M u' hu'_mem (by omega),
    ← hu'_map, pushStratIIAt_play_eq c τ N u' hu'_mem (by omega)]
  exact invTree_step_chainComp c hNM (τ.legal u' hu'_mem (by omega))

/-- Stabilized lifted strategy at level `n` from `σ : StratI (invTree c)`. -/
def invLiftIAt (σ : StratI (invTree c)) (n : ℕ) : StratI (T n) where
  play u := ((chainComp c n (n + u.length + 1) (by omega)).liftI
    (pushStratIAt c σ (n + u.length + 1))).play u
  legal u hu hev :=
    ((chainComp c n (n + u.length + 1) (by omega)).liftI
      (pushStratIAt c σ (n + u.length + 1))).legal u hu hev

theorem invLiftIAt_eq_of_ge (σ : StratI (invTree c)) (n M : ℕ) (u : List (A n))
    (hu : (T n).mem u) (hev : u.length % 2 = 0) (hM : n + u.length + 1 ≤ M) :
    (invLiftIAt c σ n).play u =
      ((chainComp c n M (by omega)).liftI (pushStratIAt c σ M)).play u := by
  let N₀ := n + u.length + 1
  have hnN₀ : n ≤ N₀ := by omega
  have hN₀M : N₀ ≤ M := hM
  rw [chainComp_liftI_trans c n N₀ M hnN₀ hN₀M]
  apply (chainComp c n N₀ hnN₀).causalI _ _ u.length _ u hu le_rfl hev
  intro v hv hlv hevv
  exact (pushStratIAt_agree c σ hN₀M v hv (by omega) hevv).symm

theorem invLiftIAt_step (σ : StratI (invTree c)) (n : ℕ) (u : List (A n))
    (hu : (T n).mem u) (hev : u.length % 2 = 0) :
    (invLiftIAt c σ n).play u = ((c n).liftI (invLiftIAt c σ (n + 1))).play u := by
  let M := n + u.length + 2
  rw [invLiftIAt_eq_of_ge c σ n M u hu hev (by omega)]
  rw [chainComp_liftI_trans c n (n + 1) M (Nat.le_succ n) (by omega)]
  have h1 : (chainComp c n (n + 1) (Nat.le_succ n)).liftI = (c n).liftI := by
    rw [chainComp_succ c n n le_rfl, chainComp_self c n le_rfl]
    funext s; rfl
  rw [h1]
  apply (c n).causalI _ _ u.length _ u hu le_rfl hev
  intro v hv hlv hevv
  exact (invLiftIAt_eq_of_ge c σ (n + 1) M v hv hevv (by omega)).symm

/-- Stabilized lifted Player II strategy at level `n` from `τ : StratII (invTree c)`. -/
def invLiftIIAt (τ : StratII (invTree c)) (n : ℕ) : StratII (T n) where
  play u := ((chainComp c n (n + u.length + 1) (by omega)).liftII
    (pushStratIIAt c τ (n + u.length + 1))).play u
  legal u hu hodd :=
    ((chainComp c n (n + u.length + 1) (by omega)).liftII
      (pushStratIIAt c τ (n + u.length + 1))).legal u hu hodd

theorem invLiftIIAt_eq_of_ge (τ : StratII (invTree c)) (n M : ℕ) (u : List (A n))
    (hu : (T n).mem u) (hodd : u.length % 2 = 1) (hM : n + u.length + 1 ≤ M) :
    (invLiftIIAt c τ n).play u =
      ((chainComp c n M (by omega)).liftII (pushStratIIAt c τ M)).play u := by
  let N₀ := n + u.length + 1
  have hnN₀ : n ≤ N₀ := by omega
  have hN₀M : N₀ ≤ M := hM
  rw [chainComp_liftII_trans c n N₀ M hnN₀ hN₀M]
  apply (chainComp c n N₀ hnN₀).causalII _ _ u.length _ u hu le_rfl hodd
  intro v hv hlv hoddv
  exact (pushStratIIAt_agree c τ hN₀M v hv (by omega) hoddv).symm

theorem invLiftIIAt_step (τ : StratII (invTree c)) (n : ℕ) (u : List (A n))
    (hu : (T n).mem u) (hodd : u.length % 2 = 1) :
    (invLiftIIAt c τ n).play u = ((c n).liftII (invLiftIIAt c τ (n + 1))).play u := by
  let M := n + u.length + 2
  rw [invLiftIIAt_eq_of_ge c τ n M u hu hodd (by omega)]
  rw [chainComp_liftII_trans c n (n + 1) M (Nat.le_succ n) (by omega)]
  have h1 : (chainComp c n (n + 1) (Nat.le_succ n)).liftII = (c n).liftII := by
    rw [chainComp_succ c n n le_rfl, chainComp_self c n le_rfl]
    funext s; rfl
  rw [h1]
  apply (c n).causalII _ _ u.length _ u hu le_rfl hodd
  intro v hv hlv hoddv
  exact (invLiftIIAt_eq_of_ge c τ (n + 1) M v hv hoddv (by omega)).symm

/-- Inverse limit covering (Kechris Lemma 20.7): `invTree c` is a `k`-covering of `T 0`. -/
def Covering.invLimit : Covering k (invTree c) (T 0) where
  step a := a 0
  mem_map u hu := hu.1 0
  bij_inj u v hu hv h1 h2 heq := invTree_bij_inj c 0 hu hv (by simpa using h1) (by simpa using h2) heq
  bij_surj u hu h1 := invTree_bij_surj c 0 hu (by simpa using h1)
  liftI σ := invLiftIAt c σ 0
  liftII τ := invLiftIIAt c τ 0
  causalI σ₁ σ₂ m h u hu hle hev := by
    dsimp [invLiftIAt]
    let M := 0 + u.length + 1
    apply (chainComp c 0 M (by omega)).causalI _ _ u.length _ u hu le_rfl hev
    intro v hv hlv hevv
    obtain ⟨u', hu'_mem, hu'_map⟩ := invTree_bij_surj c M hv (by omega)
    have hlen' : u'.length = v.length := by
      have := congrArg List.length hu'_map; simpa using this
    rw [← hu'_map, pushStratIAt_play_eq c σ₁ M u' hu'_mem (by omega),
      pushStratIAt_play_eq c σ₂ M u' hu'_mem (by omega)]
    exact congrArg (fun a => a M) (h u' hu'_mem (by omega) (by omega))
  causalII τ₁ τ₂ m h u hu hle hodd := by
    dsimp [invLiftIIAt]
    let M := 0 + u.length + 1
    apply (chainComp c 0 M (by omega)).causalII _ _ u.length _ u hu le_rfl hodd
    intro v hv hlv hoddv
    obtain ⟨u', hu'_mem, hu'_map⟩ := invTree_bij_surj c M hv (by omega)
    have hlen' : u'.length = v.length := by
      have := congrArg List.length hu'_map; simpa using this
    rw [← hu'_map, pushStratIIAt_play_eq c τ₁ M u' hu'_mem (by omega),
      pushStratIIAt_play_eq c τ₂ M u' hu'_mem (by omega)]
    exact congrArg (fun a => a M) (h u' hu'_mem (by omega) (by omega))
  agreeI_le σ u' hu' hlt hev := by
    let v := u'.map (· 0)
    have hv : (T 0).mem v := hu'.1 0
    have h1 := pushStratIAt_agree c σ (N := 0) (M := 0 + v.length + 1) (by omega) v hv
      (by simp [v]; omega) (by simp [v]; omega)
    have h2 : (invLiftIAt c σ 0).play v = (pushStratIAt c σ 0).play v := h1
    rw [h2]
    exact pushStratIAt_play_eq c σ 0 u' hu' (by omega)
  agreeII_le τ u' hu' hlt hodd := by
    let v := u'.map (· 0)
    have hv : (T 0).mem v := hu'.1 0
    have h1 := pushStratIIAt_agree c τ (N := 0) (M := 0 + v.length + 1) (by omega) v hv
      (by simp [v]; omega) (by simp [v]; omega)
    have h2 : (invLiftIIAt c τ 0).play v = (pushStratIIAt c τ 0).play v := h1
    rw [h2]
    exact pushStratIIAt_play_eq c τ 0 u' hu' (by omega)
  realizeI σ x₀ hx₀ := by
    let liftStep : ∀ n, {y : Body (T n) // ConsistentI (invLiftIAt c σ n) y} →
        {y : Body (T (n + 1)) // ConsistentI (invLiftIAt c σ (n + 1)) y} :=
      fun n ⟨y, hy⟩ =>
        have hy' : ConsistentI ((c n).liftI (invLiftIAt c σ (n + 1))) y := by
          intro m hm
          rw [hy m hm]
          exact invLiftIAt_step c σ n (takeRev m y.val) (y.property m) (by simpa using hm)
        let h := (c n).realizeI (invLiftIAt c σ (n + 1)) y hy'
        ⟨h.choose, h.choose_spec.1⟩
    let seq : ∀ n, {y : Body (T n) // ConsistentI (invLiftIAt c σ n) y} :=
      Nat.rec ⟨x₀, hx₀⟩ liftStep
    have hcompat : ∀ n m, (c n).step ((seq (n + 1)).val.val m) = (seq n).val.val m := by
      intro n m
      have hy' : ConsistentI ((c n).liftI (invLiftIAt c σ (n + 1))) (seq n).val := by
        intro r hr
        rw [(seq n).property r hr]
        exact invLiftIAt_step c σ n (takeRev r (seq n).val.val) ((seq n).val.property r) (by simpa using hr)
      change (c n).step ((liftStep n (seq n)).val.val m) = (seq n).val.val m
      dsimp only [liftStep]
      exact ((c n).realizeI (invLiftIAt c σ (n + 1)) (seq n).val hy').choose_spec.2 m
    let x'val : ℕ → InvAlpha A := fun m n => (seq n).val.val m
    have hx'mem : ∀ m, (invTree c).mem (takeRev m x'val) := by
      intro m
      refine ⟨fun n => ?_, fun n => ?_⟩
      · rw [takeRev_map]; exact (seq n).val.property m
      · rw [takeRev_map, takeRev_map, takeRev_map, takeRev_eq_iff]
        intro i _
        exact hcompat n i
    refine ⟨⟨x'val, hx'mem⟩, ?_, fun m => rfl⟩
    intro m hm
    funext n
    let N := max n (m + 1)
    have hN_ge_m : m + 1 ≤ N := le_max_right _ _
    have hN_ge_n : n ≤ N := le_max_left _ _
    have hN_eq : x'val m N = (σ.play (takeRev m x'val)) N := by
      have hcons := (seq N).property m hm
      let v := takeRev m (seq N).val.val
      have hv_mem : (T N).mem v := (seq N).val.property m
      have h1 := pushStratIAt_agree c σ (N := N) (M := N + v.length + 1) (by omega) v hv_mem
        (by simp [v]; omega) (by simp [v]; omega)
      have hinv : (invLiftIAt c σ N).play v = (pushStratIAt c σ N).play v := h1
      have hmap_x : (takeRev m x'val).map (· N) = v := takeRev_map _ _ _
      rw [show x'val m N = (seq N).val.val m from rfl, hcons, hinv, ← hmap_x]
      exact pushStratIAt_play_eq c σ N (takeRev m x'val) (hx'mem m) (by simp; omega)
    have hplay_mem := σ.legal (takeRev m x'val) (hx'mem m) (by simpa using hm)
    have hdown : ∀ d r, r + d = N → x'val m r = (σ.play (takeRev m x'val)) r := by
      intro d
      induction d with
      | zero => intro r hr; subst hr; exact hN_eq
      | succ d ih =>
        intro r hr
        have hnext := ih (r + 1) (by omega)
        have hc1 : (c r).step (x'val m (r + 1)) = x'val m r := hcompat r m
        have hc2 : (c r).step ((σ.play (takeRev m x'val)) (r + 1)) = (σ.play (takeRev m x'val)) r := by
          have h2 := hplay_mem.2 r
          simp only [List.map_cons, List.cons.injEq] at h2
          exact h2.1
        rw [← hc1, hnext, hc2]
    exact hdown (N - n) n (by omega)
  realizeII τ x₀ hx₀ := by
    let liftStep : ∀ n, {y : Body (T n) // ConsistentII (invLiftIIAt c τ n) y} →
        {y : Body (T (n + 1)) // ConsistentII (invLiftIIAt c τ (n + 1)) y} :=
      fun n ⟨y, hy⟩ =>
        have hy' : ConsistentII ((c n).liftII (invLiftIIAt c τ (n + 1))) y := by
          intro m hm
          rw [hy m hm]
          exact invLiftIIAt_step c τ n (takeRev m y.val) (y.property m) (by simpa using hm)
        let h := (c n).realizeII (invLiftIIAt c τ (n + 1)) y hy'
        ⟨h.choose, h.choose_spec.1⟩
    let seq : ∀ n, {y : Body (T n) // ConsistentII (invLiftIIAt c τ n) y} :=
      Nat.rec ⟨x₀, hx₀⟩ liftStep
    have hcompat : ∀ n m, (c n).step ((seq (n + 1)).val.val m) = (seq n).val.val m := by
      intro n m
      have hy' : ConsistentII ((c n).liftII (invLiftIIAt c τ (n + 1))) (seq n).val := by
        intro r hr
        rw [(seq n).property r hr]
        exact invLiftIIAt_step c τ n (takeRev r (seq n).val.val) ((seq n).val.property r) (by simpa using hr)
      change (c n).step ((liftStep n (seq n)).val.val m) = (seq n).val.val m
      dsimp only [liftStep]
      exact ((c n).realizeII (invLiftIIAt c τ (n + 1)) (seq n).val hy').choose_spec.2 m
    let x'val : ℕ → InvAlpha A := fun m n => (seq n).val.val m
    have hx'mem : ∀ m, (invTree c).mem (takeRev m x'val) := by
      intro m
      refine ⟨fun n => ?_, fun n => ?_⟩
      · rw [takeRev_map]; exact (seq n).val.property m
      · rw [takeRev_map, takeRev_map, takeRev_map, takeRev_eq_iff]
        intro i _
        exact hcompat n i
    refine ⟨⟨x'val, hx'mem⟩, ?_, fun m => rfl⟩
    intro m hm
    funext n
    let N := max n (m + 1)
    have hN_ge_m : m + 1 ≤ N := le_max_right _ _
    have hN_ge_n : n ≤ N := le_max_left _ _
    have hN_eq : x'val m N = (τ.play (takeRev m x'val)) N := by
      have hcons := (seq N).property m hm
      let v := takeRev m (seq N).val.val
      have hv_mem : (T N).mem v := (seq N).val.property m
      have h1 := pushStratIIAt_agree c τ (N := N) (M := N + v.length + 1) (by omega) v hv_mem
        (by simp [v]; omega) (by simp [v]; omega)
      have hinv : (invLiftIIAt c τ N).play v = (pushStratIIAt c τ N).play v := h1
      have hmap_x : (takeRev m x'val).map (· N) = v := takeRev_map _ _ _
      rw [show x'val m N = (seq N).val.val m from rfl, hcons, hinv, ← hmap_x]
      exact pushStratIIAt_play_eq c τ N (takeRev m x'val) (hx'mem m) (by simp; omega)
    have hplay_mem := τ.legal (takeRev m x'val) (hx'mem m) (by simpa using hm)
    have hdown : ∀ d r, r + d = N → x'val m r = (τ.play (takeRev m x'val)) r := by
      intro d
      induction d with
      | zero => intro r hr; subst hr; exact hN_eq
      | succ d ih =>
        intro r hr
        have hnext := ih (r + 1) (by omega)
        have hc1 : (c r).step (x'val m (r + 1)) = x'val m r := hcompat r m
        have hc2 : (c r).step ((τ.play (takeRev m x'val)) (r + 1)) = (τ.play (takeRev m x'val)) r := by
          have h2 := hplay_mem.2 r
          simp only [List.map_cons, List.cons.injEq] at h2
          exact h2.1
        rw [← hc1, hnext, hc2]
    exact hdown (N - n) n (by omega)

/-- Projection `Body (invTree c) → Body (T n)` at level `n` is continuous. -/
def invProjAt (n : ℕ) (x' : Body (invTree c)) : Body (T n) :=
  ⟨fun m => x'.val m n, fun m => by
    change (T n).mem (takeRev m ((· n) ∘ x'.val))
    rw [← takeRev_map]
    exact (x'.property m).1 n⟩

theorem invProjAt_continuous (n : ℕ) :
    @Continuous (Body (invTree c)) (Body (T n)) (bodyTop (invTree c)) (bodyTop (T n)) (invProjAt c n) := by
  let : TopologicalSpace (InvAlpha A) := ⊥
  let : TopologicalSpace (A n) := ⊥
  have : DiscreteTopology (InvAlpha A) := ⟨rfl⟩
  let : TopologicalSpace (Body (invTree c)) := bodyTop (invTree c)
  let : TopologicalSpace (Body (T n)) := bodyTop (T n)
  refine Continuous.subtype_mk (continuous_pi fun m => ?_) _
  have hcoord : @Continuous (InvAlpha A) (A n) ⊥ ⊥ (· n) := continuous_of_discreteTopology
  exact hcoord.comp (continuous_body_eval (invTree c) m)

theorem invProjAt_comp_chain (n : ℕ) (x' : Body (invTree c)) :
    (chainComp c 0 n (Nat.zero_le n)).proj (invProjAt c n x') = (Covering.invLimit c).proj x' := by
  apply Subtype.ext
  funext m
  change (chainComp c 0 n (Nat.zero_le n)).step (x'.val m n) = x'.val m 0
  have hmem := x'.property (m + 1)
  exact invTree_step_chainComp c (Nat.zero_le n) hmem

end InverseLimit

end TruthMines.Martin
