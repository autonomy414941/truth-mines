module

public import TruthMines.Martin.FiniteFiber
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Treeable countable Borel equivalence relations and embedding into `F(F_2, 2)`

We define Borel reducibility, countable Borel equivalence relations (CBERs), and treeable
CBERs, prove that the orbit equivalence relation of any free Borel action of a countably
generated free group on a standard Borel space is a treeable CBER, and construct a direct
Borel reduction from the two-copy action `twoCopyRel` to the free part of the Bernoulli
shift of `F_2` on `2^{F_2}` (`freeShiftF2Rel`).
-/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability

namespace TruthMines.Martin

/-- Borel reducibility `E ≤_B F` between equivalence relations on measurable spaces. -/
def BorelReducible {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (E : α → α → Prop) (F : β → β → Prop) : Prop :=
  ∃ f : α → β, Measurable f ∧ ∀ x y, E x y ↔ F (f x) (f y)

theorem BorelReducible.refl {α : Type} [MeasurableSpace α] (E : α → α → Prop) :
    BorelReducible E E :=
  ⟨id, measurable_id, fun _ _ => Iff.rfl⟩

theorem BorelReducible.trans {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {E : α → α → Prop} {F : β → β → Prop} {G : γ → γ → Prop}
    (h1 : BorelReducible E F) (h2 : BorelReducible F G) : BorelReducible E G := by
  rcases h1 with ⟨f, hf, hEf⟩
  rcases h2 with ⟨g, hg, hFg⟩
  exact ⟨g ∘ f, hg.comp hf, fun x y => (hEf x y).trans (hFg (f x) (f y))⟩

/-- A countable Borel equivalence relation (CBER) on a measurable space. -/
structure IsCBER {α : Type} [MeasurableSpace α] (E : α → α → Prop) : Prop where
  equiv : Equivalence E
  measurable : MeasurableSet {p : α × α | E p.1 p.2}
  countable_classes : ∀ x, {y | E x y}.Countable

/-- A treeable countable Borel equivalence relation: a CBER admitting an acyclic Borel
graphing whose connected components are precisely the `E`-classes. -/
structure IsTreeableCBER {α : Type} [MeasurableSpace α] (E : α → α → Prop) : Prop
    extends IsCBER E where
  treeable : ∃ G : SimpleGraph α,
    MeasurableSet {p : α × α | G.Adj p.1 p.2} ∧ G.IsAcyclic ∧
    ∀ x y, E x y ↔ G.Reachable x y

theorem measurableSet_eq_of_standardBorel {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {f g : α → β} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a : α | f a = g a} := by
  obtain ⟨t, _, _⟩ := ‹StandardBorelSpace β›.polish
  let : TopologicalSpace β := t
  exact measurableSet_eq_fun hf hg

/-! ### Reduced words and Cayley graph acyclicity -/

/-- Adjacent letters in `L` are never mutual inverses. -/
def NoBacktrack {α : Type} : List (α × Bool) → Prop
  | [] => True
  | [_] => True
  | (a, b) :: (a', b') :: t => (a = a' → b = b') ∧ NoBacktrack ((a', b') :: t)

theorem noBacktrack_tail {α : Type} :
    ∀ {x : α × Bool} {t : List (α × Bool)}, NoBacktrack (x :: t) → NoBacktrack t
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, h => h.2

theorem noBacktrack_append {α : Type} :
    ∀ {L₁ L₂ : List (α × Bool)}, NoBacktrack L₁ → NoBacktrack L₂ →
      (∀ x y, L₁.getLast? = some x → L₂.head? = some y → x.1 = y.1 → x.2 = y.2) →
      NoBacktrack (L₁ ++ L₂)
  | [], _, _, h2, _ => h2
  | [_], [], _, _, _ => trivial
  | [x], y :: t, _, h2, hjoin => ⟨hjoin x y rfl rfl, h2⟩
  | x :: y :: t₁, L₂, h1, h2, hjoin => by
    refine ⟨h1.1, noBacktrack_append h1.2 h2 ?_⟩
    intro u v hu hv
    have hu' : (x :: y :: t₁).getLast? = some u := by simpa using hu
    exact hjoin u v hu' hv

theorem reduce_eq_of_noBacktrack {α : Type} [DecidableEq α] :
    ∀ L : List (α × Bool), NoBacktrack L → FreeGroup.reduce L = L
  | [], _ => rfl
  | [_], _ => rfl
  | (a, b) :: (a', b') :: t, ⟨hpair, hrest⟩ => by
    have ih := reduce_eq_of_noBacktrack ((a', b') :: t) hrest
    rw [FreeGroup.reduce.cons, ih]
    dsimp only
    have hnot : ¬ (a = a' ∧ b = !b') := by
      rintro ⟨rfl, hneg⟩
      have heq := hpair rfl
      rw [heq] at hneg
      cases b' <;> cases hneg
    rw [ite_eq_right hnot]

theorem noBacktrack_reduce {α : Type} [DecidableEq α] :
    ∀ L : List (α × Bool), NoBacktrack (FreeGroup.reduce L)
  | [] => trivial
  | x :: t => by
    have ih := noBacktrack_reduce t
    rw [FreeGroup.reduce.cons]
    cases hr : FreeGroup.reduce t with
    | nil => trivial
    | cons y t' =>
      rw [hr] at ih
      dsimp only
      split_ifs with h
      · exact noBacktrack_tail ih
      · refine ⟨fun ha => ?_, ih⟩
        have hb : x.2 ≠ !y.2 := fun hb => h ⟨ha, hb⟩
        cases hx2 : x.2 <;> cases hy2 : y.2 <;> simp_all

theorem noBacktrack_toWord {α : Type} [DecidableEq α] (g : FreeGroup α) :
    NoBacktrack g.toWord := by
  rw [← FreeGroup.reduce_toWord g]
  exact noBacktrack_reduce g.toWord

theorem freeGroup_mk_cons {α : Type} (x : α × Bool) (L : List (α × Bool)) :
    FreeGroup.mk (x :: L) = FreeGroup.mk [x] * FreeGroup.mk L := rfl

theorem freeGroup_mk_pair_inv {α : Type} [DecidableEq α] (a : α) (b : Bool) :
    FreeGroup.mk [(a, b)] * FreeGroup.mk [(a, !b)] = 1 := by
  apply FreeGroup.toWord_injective
  rw [FreeGroup.mul_mk, List.singleton_append, FreeGroup.toWord_mk, FreeGroup.toWord_one,
    FreeGroup.reduce.cons, reduce_eq_of_noBacktrack [(a, !b)] trivial]
  cases b <;> simp

private def walkWord {α β : Type} {G : SimpleGraph β}
    (edgeLetter : ∀ {u v : β}, G.Adj u v → α × Bool) :
    ∀ {x y : β}, G.Walk x y → List (α × Bool)
  | _, _, .nil => []
  | _, _, .cons h p => edgeLetter h :: walkWord edgeLetter p

/-- Any free Borel action of a countably generated free group on a standard Borel space
generates a treeable countable Borel equivalence relation (via its Cayley graphing). -/
theorem freeGroupAction_isTreeableCBER {α β : Type} [Countable α] [MeasurableSpace β]
    [StandardBorelSpace β] (act : FreeGroup α →* Equiv.Perm β)
    (hmeas : ∀ g, Measurable (act g)) (hfree : ∀ g x, act g x = x → g = 1) :
    IsTreeableCBER (fun x y : β => ∃ g : FreeGroup α, act g x = y) := by
  have : Countable (FreeGroup α) := FreeGroup.toWord_injective.countable
  let E : β → β → Prop := fun x y => ∃ g : FreeGroup α, act g x = y
  have hequiv : Equivalence E :=
    ⟨fun x => ⟨1, by simp⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel]; simp⟩,
     fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [map_mul, Equiv.Perm.mul_apply, hg, hh]⟩⟩
  have hE_ms : MeasurableSet {p : β × β | E p.1 p.2} := by
    have heq : {p : β × β | E p.1 p.2} = ⋃ g : FreeGroup α, {p : β × β | act g p.1 = p.2} := by
      ext p; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun g =>
      measurableSet_eq_of_standardBorel ((hmeas g).comp measurable_fst) measurable_snd
  have hcnt : ∀ x : β, {y | E x y}.Countable := fun x => by
    have heq : {y | E x y} = range (fun g : FreeGroup α => act g x) := by ext y; simp [E]
    rw [heq]; exact Set.countable_range _
  let G : SimpleGraph β := {
    Adj := fun x y => ∃ a : α, act (FreeGroup.of a) x = y ∨ act (FreeGroup.of a)⁻¹ x = y
    symm := ⟨by
      rintro x y ⟨a, h | h⟩
      · exact ⟨a, Or.inr (by rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel]; simp)⟩
      · exact ⟨a, Or.inl (by rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel]; simp)⟩⟩
    loopless := ⟨by
      rintro x ⟨a, h | h⟩
      · have h1 := hfree (FreeGroup.of a) x h
        have hw := congrArg FreeGroup.toWord h1
        simp [FreeGroup.toWord_of] at hw
      · have h1 := inv_eq_one.mp (hfree (FreeGroup.of a)⁻¹ x h)
        have hw := congrArg FreeGroup.toWord h1
        simp [FreeGroup.toWord_of] at hw⟩
  }
  have hG_ms : MeasurableSet {p : β × β | G.Adj p.1 p.2} := by
    have heq : {p : β × β | G.Adj p.1 p.2} =
        ⋃ a : α, {p : β × β | act (FreeGroup.of a) p.1 = p.2} ∪
          {p : β × β | act (FreeGroup.of a)⁻¹ p.1 = p.2} := by
      ext p; simp [G]
    rw [heq]
    exact MeasurableSet.iUnion fun a =>
      (measurableSet_eq_of_standardBorel ((hmeas _).comp measurable_fst) measurable_snd).union
        (measurableSet_eq_of_standardBorel ((hmeas _).comp measurable_fst) measurable_snd)
  have hreach : ∀ x y : β, E x y ↔ G.Reachable x y := by
    intro x y
    constructor
    · rintro ⟨g, rfl⟩
      induction g using FreeGroup.induction_on generalizing x with
      | one => simp
      | of a => exact SimpleGraph.Adj.reachable ⟨a, Or.inl rfl⟩
      | inv_of a _ => exact SimpleGraph.Adj.reachable ⟨a, Or.inr rfl⟩
      | mul g h ihg ihh =>
        rw [map_mul, Equiv.Perm.mul_apply]
        exact (ihh x).trans (ihg (act h x))
    · rintro ⟨w⟩
      induction w with
      | nil => exact ⟨1, by simp⟩
      | cons h _ ih =>
        rcases ih with ⟨g, rfl⟩
        rcases h with ⟨a, rfl | rfl⟩
        · exact ⟨g * FreeGroup.of a, by rw [map_mul, Equiv.Perm.mul_apply]⟩
        · exact ⟨g * (FreeGroup.of a)⁻¹, by rw [map_mul, Equiv.Perm.mul_apply]⟩
  -- Acyclicity via reduced words on trails
  have hedge : ∀ {u v : β}, G.Adj u v → ∃ l : α × Bool, act (FreeGroup.mk [l]) v = u := by
    rintro u v ⟨a, h | h⟩
    · refine ⟨(a, false), ?_⟩
      change act (FreeGroup.of a)⁻¹ v = u
      rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel]; simp
    · refine ⟨(a, true), ?_⟩
      change act (FreeGroup.of a) v = u
      rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel]; simp
  let edgeLetter : ∀ {u v : β}, G.Adj u v → α × Bool := fun h => (hedge h).choose
  have hedge_spec : ∀ {u v : β} (h : G.Adj u v), act (FreeGroup.mk [edgeLetter h]) v = u :=
    fun h => (hedge h).choose_spec
  have hwalk_act : ∀ {x y : β} (w : G.Walk x y),
      act (FreeGroup.mk (walkWord edgeLetter w)) y = x := by
    intro x y w
    induction w with
    | nil =>
      change act 1 _ = _
      simp
    | cons h p ih =>
      simp only [walkWord]
      rw [freeGroup_mk_cons, map_mul, Equiv.Perm.mul_apply, ih, hedge_spec h]
  have hwalk_nb : ∀ {x y : β} (w : G.Walk x y),
      w.edges.Nodup → NoBacktrack (walkWord edgeLetter w) := by
    intro x y w
    induction w with
    | nil => intro _; trivial
    | @cons u v y h p ih =>
      cases p with
      | nil => intro _; trivial
      | @cons _ w _ h₂ p₂ =>
        intro hnodup
        have htail_nd : (SimpleGraph.Walk.cons h₂ p₂).edges.Nodup :=
          (List.nodup_cons.mp hnodup).2
        have hih := ih htail_nd
        simp only [walkWord]
        refine ⟨fun ha => ?_, hih⟩
        by_contra hb
        have hb' : (edgeLetter h₂).2 = !(edgeLetter h).2 := by
          cases h1b : (edgeLetter h).2 <;> cases h2b : (edgeLetter h₂).2
          · exact (hb (h1b.trans h2b.symm)).elim
          · rfl
          · rfl
          · exact (hb (h1b.trans h2b.symm)).elim
        have hpair_eq : edgeLetter h₂ = ((edgeLetter h).1, !(edgeLetter h).2) :=
          Prod.ext ha.symm hb'
        have hback : act (FreeGroup.mk [edgeLetter h] * FreeGroup.mk [edgeLetter h₂]) w = u := by
          rw [map_mul, Equiv.Perm.mul_apply, hedge_spec h₂, hedge_spec h]
        have hmul1 : FreeGroup.mk [edgeLetter h] * FreeGroup.mk [edgeLetter h₂] = 1 := by
          rw [hpair_eq]
          exact freeGroup_mk_pair_inv (edgeLetter h).1 (edgeLetter h).2
        rw [hmul1, map_one, Equiv.Perm.one_apply] at hback
        have hmem_head : s(u, v) ∈ (SimpleGraph.Walk.cons h₂ p₂).edges := by
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
          left
          rw [hback, Sym2.eq_swap]
        exact (List.nodup_cons.mp hnodup).1 hmem_head
  have hacyc : G.IsAcyclic := by
    intro x c hc
    have hnb : NoBacktrack (walkWord edgeLetter c) := hwalk_nb c hc.isTrail.edges_nodup
    have hred : FreeGroup.reduce (walkWord edgeLetter c) = walkWord edgeLetter c :=
      reduce_eq_of_noBacktrack _ hnb
    have hfix : act (FreeGroup.mk (walkWord edgeLetter c)) x = x := hwalk_act c
    have hone : FreeGroup.mk (walkWord edgeLetter c) = 1 := hfree _ x hfix
    have hword : walkWord edgeLetter c = [] := by
      have hw := congrArg FreeGroup.toWord hone
      rw [FreeGroup.toWord_mk, hred, FreeGroup.toWord_one] at hw
      exact hw
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h p => simp [walkWord] at hword
  exact ⟨⟨hequiv, hE_ms, hcnt⟩, G, hG_ms, hacyc, hreach⟩

/-! ### Two-copy action and free shift `F(F_2, 2)` -/

/-- Disjoint union of two copies of `Source`. -/
abbrev TwoCopy := Bool × Source

/-- Free Borel action of `Γ` on `TwoCopy` acting separately on each copy. -/
def twoCopyAction : Γ →* Equiv.Perm TwoCopy where
  toFun g := {
    toFun := fun p => (p.1, action g p.2)
    invFun := fun p => (p.1, action g⁻¹ p.2)
    left_inv := fun ⟨c, p⟩ => Prod.ext rfl (by
      dsimp only
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel]; simp)
    right_inv := fun ⟨c, p⟩ => Prod.ext rfl (by
      dsimp only
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel]; simp)
  }
  map_one' := Equiv.ext fun ⟨_, _⟩ => Prod.ext rfl (by simp)
  map_mul' g h := Equiv.ext fun ⟨_, _⟩ => Prod.ext rfl (by simp [map_mul, Equiv.Perm.mul_apply])

theorem twoCopyAction_measurable (g : Γ) : Measurable (twoCopyAction g) := by
  change Measurable (fun p : TwoCopy => (p.1, action g p.2))
  exact measurable_fst.prodMk ((action_measurable g).comp measurable_snd)

theorem twoCopyAction_free (g : Γ) (p : TwoCopy) (h : twoCopyAction g p = p) : g = 1 :=
  action_free g p.2 (by simpa [twoCopyAction] using congrArg Prod.snd h)

/-- Orbit equivalence relation of `twoCopyAction` on `TwoCopy`. -/
def twoCopyRel (p q : TwoCopy) : Prop := ∃ g : Γ, twoCopyAction g p = q

theorem twoCopyRel_isTreeableCBER : IsTreeableCBER twoCopyRel :=
  freeGroupAction_isTreeableCBER twoCopyAction twoCopyAction_measurable twoCopyAction_free

/-- Free part of the left Bernoulli shift of `F_2 = FreeGroup (Fin 2)` on `2^{F_2}`. -/
def FreeShiftF2Part : Set (FreeGroup (Fin 2) → Bool) :=
  {x | ∀ g : FreeGroup (Fin 2), g ≠ 1 → (fun h => x (g⁻¹ * h)) ≠ x}

instance : Countable (FreeGroup (Fin 2)) := FreeGroup.toWord_injective.countable

theorem measurableSet_freeShiftF2Part : MeasurableSet FreeShiftF2Part := by
  have heq : FreeShiftF2Part =
      ⋂ g : FreeGroup (Fin 2), ⋂ (_ : g ≠ 1),
        ⋃ h : FreeGroup (Fin 2), {x : FreeGroup (Fin 2) → Bool | x (g⁻¹ * h) ≠ x h} := by
    ext x
    simp only [FreeShiftF2Part, mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine forall_congr' fun g => imp_congr_right fun _ => ?_
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    · rintro ⟨h, hh⟩ heq
      exact hh (congrFun heq h)
  rw [heq]
  exact MeasurableSet.iInter fun g => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun h =>
    (measurableSet_eq_fun (measurable_pi_apply (g⁻¹ * h)) (measurable_pi_apply h)).compl

/-- Standard Borel space of the free part of the Bernoulli shift of `F_2` on `2^{F_2}`. -/
abbrev FreeShiftF2Space := FreeShiftF2Part

instance : StandardBorelSpace FreeShiftF2Space := measurableSet_freeShiftF2Part.standardBorel

/-- Left shift action of `F_2` on `FreeShiftF2Space`. -/
def freeShiftF2Action : FreeGroup (Fin 2) →* Equiv.Perm FreeShiftF2Space where
  toFun g := {
    toFun := fun x => ⟨fun h => x.val (g⁻¹ * h), by
      intro k hk heq
      have hconj : g⁻¹ * k * g ≠ 1 := by
        intro h1
        apply hk
        have := congrArg (fun z => g * z * g⁻¹) h1
        simpa [mul_assoc] using this
      apply x.property (g⁻¹ * k * g) hconj
      funext h
      have h' := congrFun heq (g * h)
      simpa [mul_assoc] using h'⟩
    invFun := fun x => ⟨fun h => x.val (g * h), by
      intro k hk heq
      have hconj : g * k * g⁻¹ ≠ 1 := by
        intro h1
        apply hk
        have := congrArg (fun z => g⁻¹ * z * g) h1
        simpa [mul_assoc] using this
      apply x.property (g * k * g⁻¹) hconj
      funext h
      have h' := congrFun heq (g⁻¹ * h)
      simpa [mul_assoc] using h'⟩
    left_inv := fun x => Subtype.ext (funext fun h => by simp)
    right_inv := fun x => Subtype.ext (funext fun h => by simp)
  }
  map_one' := by ext x h; simp
  map_mul' g k := by ext x h; simp [mul_assoc]

theorem freeShiftF2Action_measurable (g : FreeGroup (Fin 2)) :
    Measurable (freeShiftF2Action g) := by
  refine Measurable.subtype_mk ?_
  refine Measurable.of_eval fun h => ?_
  exact (measurable_pi_apply (g⁻¹ * h)).comp measurable_subtype_coe

theorem freeShiftF2Action_free (g : FreeGroup (Fin 2)) (x : FreeShiftF2Space)
    (h : freeShiftF2Action g x = x) : g = 1 := by
  by_contra hne
  exact x.property g hne (congrArg Subtype.val h)

/-- Orbit equivalence relation `F(F_2, 2)` on `FreeShiftF2Space`. -/
def freeShiftF2Rel (x y : FreeShiftF2Space) : Prop :=
  ∃ g : FreeGroup (Fin 2), freeShiftF2Action g x = y

theorem freeShiftF2Rel_isTreeableCBER : IsTreeableCBER freeShiftF2Rel :=
  freeGroupAction_isTreeableCBER freeShiftF2Action freeShiftF2Action_measurable
    freeShiftF2Action_free

/-! ### Subgroup embedding `Γ ↪ F_2` and direct Borel reduction `twoCopyRel ≤_B F(F_2, 2)` -/

/-- First free generator `a` of `F_2 = FreeGroup (Fin 2)`. -/
def fgA : FreeGroup (Fin 2) := FreeGroup.of 0

/-- Second free generator `b` of `F_2 = FreeGroup (Fin 2)`. -/
def fgB : FreeGroup (Fin 2) := FreeGroup.of 1

/-- Injection `Alphabet ↪ ℕ`. -/
def alphaNat : Alphabet ↪ ℕ :=
  ⟨(Countable.exists_injective_nat Alphabet).choose,
   (Countable.exists_injective_nat Alphabet).choose_spec⟩

/-- Group homomorphism `ψ : Γ →* F_2` sending `α ↦ a^{e(α)+2} b a^{-(e(α)+2)}`. -/
def ψ : Γ →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun α =>
    fgA ^ ((alphaNat α : ℤ) + 2) * fgB * fgA ^ (-((alphaNat α : ℤ) + 2))

private def genRun (i : Fin 2) (k : ℤ) : List (Fin 2 × Bool) :=
  if 0 ≤ k then List.replicate k.toNat (i, true)
  else List.replicate (-k).toNat (i, false)

private theorem noBacktrack_replicate {α : Type} (x : α × Bool) :
    ∀ n : ℕ, NoBacktrack (List.replicate n x)
  | 0 => trivial
  | 1 => trivial
  | n + 2 => ⟨fun _ => rfl, noBacktrack_replicate x (n + 1)⟩

private theorem noBacktrack_genRun (i : Fin 2) (k : ℤ) : NoBacktrack (genRun i k) := by
  unfold genRun
  split_ifs <;> exact noBacktrack_replicate _ _

private theorem freeGroup_mk_replicate_true (i : Fin 2) :
    ∀ n : ℕ, FreeGroup.mk (List.replicate n (i, true)) = (FreeGroup.of i) ^ n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, freeGroup_mk_cons, freeGroup_mk_replicate_true i n, pow_succ']
    rfl

private theorem freeGroup_mk_replicate_false (i : Fin 2) :
    ∀ n : ℕ, FreeGroup.mk (List.replicate n (i, false)) = (FreeGroup.of i)⁻¹ ^ n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, freeGroup_mk_cons, freeGroup_mk_replicate_false i n, pow_succ']
    rfl

private theorem freeGroup_mk_genRun (i : Fin 2) (k : ℤ) :
    FreeGroup.mk (genRun i k) = (FreeGroup.of i) ^ k := by
  unfold genRun
  split_ifs with hk
  · rw [freeGroup_mk_replicate_true]
    have h := Int.toNat_of_nonneg hk
    conv_rhs => rw [← h]
    exact (zpow_natCast (FreeGroup.of i) k.toNat).symm
  · rw [freeGroup_mk_replicate_false]
    have hk' : 0 ≤ -k := by omega
    have h := Int.toNat_of_nonneg hk'
    have hk_eq : k = -((-k).toNat : ℤ) := by omega
    conv_rhs => rw [hk_eq]
    rw [zpow_neg, zpow_natCast, inv_pow]

private theorem genRun_mem_fst {i : Fin 2} {k : ℤ} {x : Fin 2 × Bool}
    (hx : x ∈ genRun i k) : x.1 = i := by
  unfold genRun at hx
  split_ifs at hx
  · rw [List.mem_replicate] at hx; exact congrArg Prod.fst hx.2
  · rw [List.mem_replicate] at hx; exact congrArg Prod.fst hx.2

private theorem genRun_ne_nil {i : Fin 2} {k : ℤ} (hk : k ≠ 0) : genRun i k ≠ [] := by
  unfold genRun
  split_ifs with h0
  · simp [List.replicate_eq_nil_iff]; omega
  · simp [List.replicate_eq_nil_iff]; omega

private def ψBody : List (Alphabet × Bool) → List (Fin 2 × Bool)
  | [] => []
  | [(_, s)] => [(1, s)]
  | (α₁, s₁) :: (α₂, s₂) :: t =>
    (1, s₁) :: genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ)) ++ ψBody ((α₂, s₂) :: t)

private theorem ψBody_head? (α : Alphabet) (s : Bool) (t : List (Alphabet × Bool)) :
    (ψBody ((α, s) :: t)).head? = some (1, s) := by
  cases t with
  | nil => rfl
  | cons x t' => rfl

private theorem ψBody_getLast? :
    ∀ (w : List (Alphabet × Bool)), w ≠ [] →
      ∃ s : Bool, (ψBody w).getLast? = some (1, s)
  | [], hw => (hw rfl).elim
  | [(_, s)], _ => ⟨s, rfl⟩
  | (α₁, s₁) :: (α₂, s₂) :: t, _ => by
    obtain ⟨s, hs⟩ := ψBody_getLast? ((α₂, s₂) :: t) (List.cons_ne_nil _ _)
    refine ⟨s, ?_⟩
    simp only [ψBody]
    have hne : ψBody ((α₂, s₂) :: t) ≠ [] := by
      intro he; rw [he] at hs; simp at hs
    rw [List.getLast?_append_of_ne_nil _ hne]
    exact hs

private theorem noBacktrack_ψBody :
    ∀ w : List (Alphabet × Bool), NoBacktrack w → NoBacktrack (ψBody w)
  | [], _ => trivial
  | [(_, _)], _ => trivial
  | (α₁, s₁) :: (α₂, s₂) :: t, ⟨hpair, hrest⟩ => by
    have ih := noBacktrack_ψBody ((α₂, s₂) :: t) hrest
    change NoBacktrack (((1, s₁) :: genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ))) ++
      ψBody ((α₂, s₂) :: t))
    by_cases hα : α₁ = α₂
    · subst hα
      have hs : s₁ = s₂ := hpair rfl
      have hrun : genRun 0 ((alphaNat α₁ : ℤ) - (alphaNat α₁ : ℤ)) = [] := by
        simp [genRun]
      rw [hrun]
      apply noBacktrack_append (L₁ := [(1, s₁)]) trivial ih
      intro x y hx hy _
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      rw [ψBody_head?] at hy
      injection hy with hy
      rw [← hx, ← hy, hs]
    · have hk_ne : (alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ) ≠ 0 := by
        intro h0
        have heq : alphaNat α₂ = alphaNat α₁ := by omega
        exact hα (alphaNat.injective heq).symm
      have hrun_ne : genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ)) ≠ [] :=
        genRun_ne_nil hk_ne
      have hleft : NoBacktrack ((1, s₁) :: genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ))) := by
        have hnb_r := noBacktrack_genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ))
        have := noBacktrack_append (L₁ := [(1, s₁)])
          (L₂ := genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ))) trivial hnb_r
          (fun x y hx hy hfst => by
            simp only [List.getLast?_singleton, Option.some.injEq] at hx
            have hy_mem : y ∈ genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ)) :=
              List.mem_of_head? hy
            have hy1 := genRun_mem_fst hy_mem
            rw [← hx, hy1] at hfst
            dsimp only at hfst
            exact absurd hfst (by decide))
        simpa using this
      apply noBacktrack_append hleft ih
      intro x y hx hy hfst
      have hx_last : (genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ))).getLast? = some x := by
        cases hrun : genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ)) with
        | nil => exact (hrun_ne hrun).elim
        | cons z zs =>
          rw [hrun, List.getLast?_cons_cons] at hx
          exact hx
      have hx_mem : x ∈ genRun 0 ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ)) :=
        List.mem_of_getLast? hx_last
      have hx1 : x.1 = 0 := genRun_mem_fst hx_mem
      rw [ψBody_head?] at hy
      injection hy with hy
      rw [hx1, ← hy] at hfst
      dsimp only at hfst
      exact absurd hfst (by decide)

private theorem freeGroup_mk_ψBody :
    ∀ (α : Alphabet) (s : Bool) (t : List (Alphabet × Bool)),
      ∃ α_last : Alphabet,
        FreeGroup.mk (genRun 0 ((alphaNat α : ℤ) + 2) ++ ψBody ((α, s) :: t) ++
          genRun 0 (-((alphaNat α_last : ℤ) + 2))) =
        ψ (FreeGroup.mk ((α, s) :: t))
  | α, s, [] => by
    refine ⟨α, ?_⟩
    simp only [ψBody, List.append_assoc, ← FreeGroup.mul_mk]
    rw [freeGroup_mk_genRun, freeGroup_mk_genRun]
    cases s
    · change fgA ^ ((alphaNat α : ℤ) + 2) * (fgB⁻¹ * fgA ^ (-((alphaNat α : ℤ) + 2))) =
        ψ (FreeGroup.of α)⁻¹
      rw [map_inv, ψ, FreeGroup.lift_apply_of]
      group
    · change fgA ^ ((alphaNat α : ℤ) + 2) * (fgB * fgA ^ (-((alphaNat α : ℤ) + 2))) =
        ψ (FreeGroup.of α)
      rw [ψ, FreeGroup.lift_apply_of]
      group
  | α₁, s₁, (α₂, s₂) :: t => by
    obtain ⟨α_last, ih⟩ := freeGroup_mk_ψBody α₂ s₂ t
    refine ⟨α_last, ?_⟩
    rw [freeGroup_mk_cons, map_mul, ← ih]
    have hstep : ψ (FreeGroup.mk [(α₁, s₁)]) =
        fgA ^ ((alphaNat α₁ : ℤ) + 2) * FreeGroup.mk [(1, s₁)] *
          fgA ^ (-((alphaNat α₁ : ℤ) + 2)) := by
      cases s₁
      · change ψ (FreeGroup.of α₁)⁻¹ = _
        rw [map_inv, ψ, FreeGroup.lift_apply_of]
        change (fgA ^ ((alphaNat α₁ : ℤ) + 2) * fgB * fgA ^ (-((alphaNat α₁ : ℤ) + 2)))⁻¹ =
          fgA ^ ((alphaNat α₁ : ℤ) + 2) * fgB⁻¹ * fgA ^ (-((alphaNat α₁ : ℤ) + 2))
        group
      · change ψ (FreeGroup.of α₁) = _
        rw [ψ, FreeGroup.lift_apply_of]
        rfl
    rw [hstep]
    simp only [ψBody, List.cons_append, List.append_assoc, ← FreeGroup.mul_mk]
    rw [freeGroup_mk_cons]
    simp only [← FreeGroup.mul_mk]
    rw [freeGroup_mk_genRun, freeGroup_mk_genRun, freeGroup_mk_genRun, freeGroup_mk_genRun]
    have hexp : fgA ^ ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ)) =
        fgA ^ (-((alphaNat α₁ : ℤ) + 2)) * fgA ^ ((alphaNat α₂ : ℤ) + 2) := by
      rw [← zpow_add]
      congr 1; omega
    change fgA ^ ((alphaNat α₁ : ℤ) + 2) *
        (FreeGroup.mk [(1, s₁)] * (fgA ^ ((alphaNat α₂ : ℤ) - (alphaNat α₁ : ℤ)) *
          (FreeGroup.mk (ψBody ((α₂, s₂) :: t)) * fgA ^ (-((alphaNat α_last : ℤ) + 2))))) =
      fgA ^ ((alphaNat α₁ : ℤ) + 2) * FreeGroup.mk [(1, s₁)] * fgA ^ (-((alphaNat α₁ : ℤ) + 2)) *
        (fgA ^ ((alphaNat α₂ : ℤ) + 2) *
          (FreeGroup.mk (ψBody ((α₂, s₂) :: t)) * fgA ^ (-((alphaNat α_last : ℤ) + 2))))
    rw [hexp]
    group

/-- For every non-identity `g : Γ`, `(ψ g).toWord` begins with `(0, true)`. -/
theorem ψ_toWord_head {g : Γ} (hg : g ≠ 1) : (ψ g).toWord.head? = some (0, true) := by
  have hne : g.toWord ≠ [] := by
    intro h0
    apply hg
    rw [← FreeGroup.mk_toWord (x := g), h0]; rfl
  have hnb_w : NoBacktrack g.toWord := noBacktrack_toWord g
  cases hw : g.toWord with
  | nil => exact (hne hw).elim
  | cons x t =>
    rcases x with ⟨α, s⟩
    rw [hw] at hnb_w
    obtain ⟨α_last, hmk⟩ := freeGroup_mk_ψBody α s t
    have hψ_eq : FreeGroup.mk (genRun 0 ((alphaNat α : ℤ) + 2) ++ ψBody ((α, s) :: t) ++
        genRun 0 (-((alphaNat α_last : ℤ) + 2))) = ψ g := by
      rw [hmk, ← hw, FreeGroup.mk_toWord]
    have hnb_body : NoBacktrack (ψBody ((α, s) :: t)) := noBacktrack_ψBody _ hnb_w
    have hnb1 : NoBacktrack (genRun 0 ((alphaNat α : ℤ) + 2) ++ ψBody ((α, s) :: t)) := by
      apply noBacktrack_append (noBacktrack_genRun 0 _) hnb_body
      intro u v hu hv hfst
      have hu1 : u.1 = 0 := genRun_mem_fst (List.mem_of_getLast? hu)
      rw [ψBody_head?] at hv
      injection hv with hv
      rw [hu1, ← hv] at hfst
      dsimp only at hfst
      exact absurd hfst (by decide)
    have hnb2 : NoBacktrack (genRun 0 ((alphaNat α : ℤ) + 2) ++ ψBody ((α, s) :: t) ++
        genRun 0 (-((alphaNat α_last : ℤ) + 2))) := by
      apply noBacktrack_append hnb1 (noBacktrack_genRun 0 _)
      intro u v hu hv hfst
      obtain ⟨s_last, hs_last⟩ := ψBody_getLast? ((α, s) :: t) (List.cons_ne_nil _ _)
      have hbody_ne : ψBody ((α, s) :: t) ≠ [] := by
        intro h0; rw [h0] at hs_last; simp at hs_last
      rw [List.getLast?_append_of_ne_nil _ hbody_ne, hs_last] at hu
      injection hu with hu
      have hv1 : v.1 = 0 := genRun_mem_fst (List.mem_of_head? hv)
      rw [← hu, hv1] at hfst
      dsimp only at hfst
      exact absurd hfst (by decide)
    have hword : (ψ g).toWord = genRun 0 ((alphaNat α : ℤ) + 2) ++ ψBody ((α, s) :: t) ++
        genRun 0 (-((alphaNat α_last : ℤ) + 2)) := by
      rw [← hψ_eq, FreeGroup.toWord_mk, reduce_eq_of_noBacktrack _ hnb2]
    rw [hword]
    have hpos : (0 : ℤ) ≤ (alphaNat α : ℤ) + 2 := by omega
    have htoNat : ((alphaNat α : ℤ) + 2).toNat = alphaNat α + 2 := by omega
    simp [genRun, hpos, htoNat, List.replicate_succ]

theorem ψ_injective : Function.Injective ψ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  have hh := ψ_toWord_head hne
  rw [hg, FreeGroup.toWord_one] at hh
  simp at hh

theorem ψ_disjoint_zpowers_b (g : Γ) (m : ℤ) (h : ψ g = fgB ^ m) : g = 1 ∧ m = 0 := by
  have hg1 : g = 1 := by
    by_contra hne
    have hh := ψ_toWord_head hne
    have hbm : (fgB ^ m).toWord = genRun 1 m := by
      change (FreeGroup.of (1 : Fin 2) ^ m).toWord = genRun 1 m
      rw [← freeGroup_mk_genRun 1 m, FreeGroup.toWord_mk,
        reduce_eq_of_noBacktrack _ (noBacktrack_genRun 1 m)]
    rw [h, hbm] at hh
    have hmem : ((0 : Fin 2), true) ∈ genRun 1 m := List.mem_of_head? hh
    exact absurd (genRun_mem_fst hmem) (by decide)
  refine ⟨hg1, ?_⟩
  rw [hg1, map_one] at h
  have hbm : (fgB ^ m).toWord = genRun 1 m := by
    change (FreeGroup.of (1 : Fin 2) ^ m).toWord = genRun 1 m
    rw [← freeGroup_mk_genRun 1 m, FreeGroup.toWord_mk,
      reduce_eq_of_noBacktrack _ (noBacktrack_genRun 1 m)]
  rw [← h, FreeGroup.toWord_one] at hbm
  by_contra hm0
  exact genRun_ne_nil hm0 hbm.symm

theorem ψ_coset_unique {g₁ g₂ : Γ} {m₁ m₂ : ℤ}
    (h : ψ g₁ * fgB ^ m₁ = ψ g₂ * fgB ^ m₂) : g₁ = g₂ ∧ m₁ = m₂ := by
  have h' : ψ (g₂⁻¹ * g₁) = fgB ^ (m₂ - m₁) := by
    rw [map_mul, map_inv, zpow_sub]
    calc (ψ g₂)⁻¹ * ψ g₁ = (ψ g₂)⁻¹ * (ψ g₁ * fgB ^ m₁) * (fgB ^ m₁)⁻¹ := by group
      _ = (ψ g₂)⁻¹ * (ψ g₂ * fgB ^ m₂) * (fgB ^ m₁)⁻¹ := by rw [h]
      _ = fgB ^ m₂ * (fgB ^ m₁)⁻¹ := by group
  obtain ⟨hg, hm⟩ := ψ_disjoint_zpowers_b (g₂⁻¹ * g₁) (m₂ - m₁) h'
  exact ⟨(inv_mul_eq_one.mp hg).symm, by omega⟩

/-! ### Direct Borel reduction `twoCopyRel ≤_B freeShiftF2Rel` -/

/-- Measurable injection `ι : TwoCopy → (ℕ → Bool)`. -/
def encodePoint (p : TwoCopy) : ℕ → Bool
  | 0 => p.1
  | n + 1 =>
    if n % 2 = 0 then packCantor.symm p.2.1 (n / 2)
    else packCantor.symm p.2.2.val (n / 2)

theorem encodePoint_injective : Function.Injective encodePoint := by
  rintro ⟨c₁, b₁, x₁⟩ ⟨c₂, b₂, x₂⟩ h
  have hc : c₁ = c₂ := congrFun h 0
  have hb : b₁ = b₂ := by
    apply packCantor.symm.injective
    funext k
    have hk := congrFun h (2 * k + 1)
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simpa [encodePoint, hmod, hdiv] using hk
  have hx : x₁ = x₂ := by
    apply Subtype.ext
    apply packCantor.symm.injective
    funext k
    have hk := congrFun h (2 * k + 2)
    have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simpa [encodePoint, hmod, hdiv] using hk
  exact Prod.ext hc (Prod.ext hb hx)

theorem encodePoint_measurable (n : ℕ) : Measurable (fun p : TwoCopy => encodePoint p n) := by
  cases n with
  | zero => exact measurable_fst
  | succ n =>
    simp only [encodePoint]
    split_ifs
    · exact (measurable_pi_apply (n / 2)).comp
        (measurable_packCantor_symm.comp (measurable_fst.comp measurable_snd))
    · exact (measurable_pi_apply (n / 2)).comp
        (measurable_packCantor_symm.comp (measurable_snd.subtype_coe.comp measurable_snd))

/-- Raw `2^{F_2}` coding of `p : TwoCopy`: places a 3-consecutive-`true` coset marker at
`ψ g * {1, b, b^2}` and writes `encodePoint (twoCopyAction g⁻¹ p) n` at `ψ g * b^{2n+4}`. -/
def encodeTwoCopyRaw (p : TwoCopy) (h : FreeGroup (Fin 2)) : Bool :=
  if ∃ g : Γ, h = ψ g ∨ h = ψ g * fgB ∨ h = ψ g * fgB ^ (2 : ℤ) then true
  else if hex : ∃ (g : Γ) (n : ℕ), h = ψ g * fgB ^ (2 * (n : ℤ) + 4) then
    encodePoint (twoCopyAction hex.choose⁻¹ p) hex.choose_spec.choose
  else false

private theorem encodeTwoCopyRaw_marker (p : TwoCopy) (g : Γ) (m : ℤ)
    (hm : m = 0 ∨ m = 1 ∨ m = 2) :
    encodeTwoCopyRaw p (ψ g * fgB ^ m) = true := by
  unfold encodeTwoCopyRaw
  have hex : ∃ g' : Γ, ψ g * fgB ^ m = ψ g' ∨ ψ g * fgB ^ m = ψ g' * fgB ∨
      ψ g * fgB ^ m = ψ g' * fgB ^ (2 : ℤ) := by
    refine ⟨g, ?_⟩
    rcases hm with rfl | rfl | rfl
    · left; simp
    · right; left; simp
    · right; right; rfl
  exact ite_eq_left hex

private theorem encodeTwoCopyRaw_data (p : TwoCopy) (g : Γ) (n : ℕ) :
    encodeTwoCopyRaw p (ψ g * fgB ^ (2 * (n : ℤ) + 4)) =
      encodePoint (twoCopyAction g⁻¹ p) n := by
  unfold encodeTwoCopyRaw
  have hno : ¬ ∃ g' : Γ, ψ g * fgB ^ (2 * (n : ℤ) + 4) = ψ g' ∨
      ψ g * fgB ^ (2 * (n : ℤ) + 4) = ψ g' * fgB ∨
      ψ g * fgB ^ (2 * (n : ℤ) + 4) = ψ g' * fgB ^ (2 : ℤ) := by
    rintro ⟨g', h0 | h1 | h2⟩
    · have h0' : ψ g * fgB ^ (2 * (n : ℤ) + 4) = ψ g' * fgB ^ (0 : ℤ) := by simpa using h0
      have := (ψ_coset_unique h0').2; omega
    · have h1' : ψ g * fgB ^ (2 * (n : ℤ) + 4) = ψ g' * fgB ^ (1 : ℤ) := by simpa using h1
      have := (ψ_coset_unique h1').2; omega
    · have := (ψ_coset_unique h2).2; omega
  have hex : ∃ (g' : Γ) (n' : ℕ), ψ g * fgB ^ (2 * (n : ℤ) + 4) =
      ψ g' * fgB ^ (2 * (n' : ℤ) + 4) := ⟨g, n, rfl⟩
  rw [ite_eq_right hno, dite_eq_left hex]
  obtain ⟨hg, hm⟩ := ψ_coset_unique hex.choose_spec.choose_spec
  have hn : n = hex.choose_spec.choose := by omega
  exact congrArg₂ (fun g' n' => encodePoint (twoCopyAction g'⁻¹ p) n') hg.symm hn.symm

private theorem encodeTwoCopyRaw_eq_true_imp (p : TwoCopy) (h : FreeGroup (Fin 2))
    (ht : encodeTwoCopyRaw p h = true) :
    ∃ (g : Γ) (m : ℤ), h = ψ g * fgB ^ m ∧ (m = 0 ∨ m = 1 ∨ m = 2 ∨ ∃ n : ℕ, m = 2 * (n : ℤ) + 4) := by
  unfold encodeTwoCopyRaw at ht
  by_cases h1 : ∃ g : Γ, h = ψ g ∨ h = ψ g * fgB ∨ h = ψ g * fgB ^ (2 : ℤ)
  · rcases h1 with ⟨g, rfl | rfl | rfl⟩
    · exact ⟨g, 0, by simp, Or.inl rfl⟩
    · exact ⟨g, 1, by simp, Or.inr (Or.inl rfl)⟩
    · exact ⟨g, 2, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · rw [ite_eq_right h1] at ht
    by_cases h2 : ∃ (g : Γ) (n : ℕ), h = ψ g * fgB ^ (2 * (n : ℤ) + 4)
    · rcases h2 with ⟨g, n, rfl⟩
      exact ⟨g, 2 * (n : ℤ) + 4, rfl, Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))⟩
    · rw [dite_eq_right h2] at ht
      exact Bool.noConfusion ht

/-- The unique 3-consecutive-`true` run in the `b`-direction characterizes coset origins `ψ g`. -/
private theorem encodeTwoCopyRaw_triple_true_iff (p : TwoCopy) (h : FreeGroup (Fin 2)) :
    (encodeTwoCopyRaw p h = true ∧ encodeTwoCopyRaw p (h * fgB) = true ∧
      encodeTwoCopyRaw p (h * fgB ^ (2 : ℤ)) = true) ↔ ∃ g : Γ, h = ψ g := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨g₀, m₀, rfl, hm₀⟩ := encodeTwoCopyRaw_eq_true_imp p h h0
    obtain ⟨g₁, m₁, heq1, hm₁⟩ := encodeTwoCopyRaw_eq_true_imp p (ψ g₀ * fgB ^ m₀ * fgB) h1
    obtain ⟨g₂, m₂, heq2, hm₂⟩ :=
      encodeTwoCopyRaw_eq_true_imp p (ψ g₀ * fgB ^ m₀ * fgB ^ (2 : ℤ)) h2
    have hmul1 : ψ g₀ * fgB ^ (m₀ + 1) = ψ g₁ * fgB ^ m₁ := by
      rw [zpow_add, zpow_one, ← mul_assoc]; exact heq1
    have hmul2 : ψ g₀ * fgB ^ (m₀ + 2) = ψ g₂ * fgB ^ m₂ := by
      rw [zpow_add, ← mul_assoc]; exact heq2
    have hm1_eq : m₁ = m₀ + 1 := (ψ_coset_unique hmul1).2.symm
    have hm2_eq : m₂ = m₀ + 2 := (ψ_coset_unique hmul2).2.symm
    have hm0_zero : m₀ = 0 := by
      rcases hm₀ with rfl | rfl | rfl | ⟨n₀, rfl⟩
      · rfl
      · exfalso
        rw [hm2_eq] at hm₂
        rcases hm₂ with h | h | h | ⟨n₂, h⟩ <;> omega
      · exfalso
        rw [hm1_eq] at hm₁
        rcases hm₁ with h | h | h | ⟨n₁, h⟩ <;> omega
      · exfalso
        rw [hm1_eq] at hm₁
        rcases hm₁ with h | h | h | ⟨n₁, h⟩ <;> omega
    refine ⟨g₀, ?_⟩
    rw [hm0_zero]; simp
  · rintro ⟨g, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using encodeTwoCopyRaw_marker p g 0 (Or.inl rfl)
    · simpa using encodeTwoCopyRaw_marker p g 1 (Or.inr (Or.inl rfl))
    · exact encodeTwoCopyRaw_marker p g 2 (Or.inr (Or.inr rfl))

private theorem encodeTwoCopyRaw_equivariant (g₀ : Γ) (p : TwoCopy) (h : FreeGroup (Fin 2)) :
    encodeTwoCopyRaw p ((ψ g₀)⁻¹ * h) = encodeTwoCopyRaw (twoCopyAction g₀ p) h := by
  have hψinv : (ψ g₀)⁻¹ = ψ g₀⁻¹ := (map_inv ψ g₀).symm
  by_cases h1 : ∃ g : Γ, h = ψ g ∨ h = ψ g * fgB ∨ h = ψ g * fgB ^ (2 : ℤ)
  · rcases h1 with ⟨g, rfl | rfl | rfl⟩
    · have hl : (ψ g₀)⁻¹ * ψ g = ψ (g₀⁻¹ * g) * fgB ^ (0 : ℤ) := by rw [hψinv, map_mul]; simp
      have hr : ψ g = ψ g * fgB ^ (0 : ℤ) := by simp
      rw [hl, encodeTwoCopyRaw_marker _ _ 0 (Or.inl rfl)]
      conv_rhs => rw [hr]
      rw [encodeTwoCopyRaw_marker _ _ 0 (Or.inl rfl)]
    · have hl : (ψ g₀)⁻¹ * (ψ g * fgB) = ψ (g₀⁻¹ * g) * fgB ^ (1 : ℤ) := by
        rw [hψinv, map_mul]; group
      have hr : ψ g * fgB = ψ g * fgB ^ (1 : ℤ) := by simp
      rw [hl, encodeTwoCopyRaw_marker _ _ 1 (Or.inr (Or.inl rfl))]
      conv_rhs => rw [hr]
      rw [encodeTwoCopyRaw_marker _ _ 1 (Or.inr (Or.inl rfl))]
    · have hl : (ψ g₀)⁻¹ * (ψ g * fgB ^ (2 : ℤ)) = ψ (g₀⁻¹ * g) * fgB ^ (2 : ℤ) := by
        rw [hψinv, map_mul]; group
      rw [hl, encodeTwoCopyRaw_marker _ _ 2 (Or.inr (Or.inr rfl)),
        encodeTwoCopyRaw_marker _ _ 2 (Or.inr (Or.inr rfl))]
  · by_cases h2 : ∃ (g : Γ) (n : ℕ), h = ψ g * fgB ^ (2 * (n : ℤ) + 4)
    · rcases h2 with ⟨g, n, rfl⟩
      have hl : (ψ g₀)⁻¹ * (ψ g * fgB ^ (2 * (n : ℤ) + 4)) =
          ψ (g₀⁻¹ * g) * fgB ^ (2 * (n : ℤ) + 4) := by
        rw [hψinv, map_mul]; group
      rw [hl, encodeTwoCopyRaw_data, encodeTwoCopyRaw_data]
      congr 1
      have hact : twoCopyAction (g₀⁻¹ * g)⁻¹ p = twoCopyAction g⁻¹ (twoCopyAction g₀ p) := by
        rw [mul_inv_rev, inv_inv, map_mul, Equiv.Perm.mul_apply]
      rw [hact]
    · have h1' : ¬ ∃ g : Γ, (ψ g₀)⁻¹ * h = ψ g ∨ (ψ g₀)⁻¹ * h = ψ g * fgB ∨
          (ψ g₀)⁻¹ * h = ψ g * fgB ^ (2 : ℤ) := by
        rintro ⟨g, heq | heq | heq⟩
        · exact h1 ⟨g₀ * g, Or.inl (by rw [map_mul, ← heq]; group)⟩
        · exact h1 ⟨g₀ * g, Or.inr (Or.inl (by rw [map_mul, mul_assoc, ← heq]; group))⟩
        · exact h1 ⟨g₀ * g, Or.inr (Or.inr (by rw [map_mul, mul_assoc, ← heq]; group))⟩
      have h2' : ¬ ∃ (g : Γ) (n : ℕ), (ψ g₀)⁻¹ * h = ψ g * fgB ^ (2 * (n : ℤ) + 4) := by
        rintro ⟨g, n, heq⟩
        exact h2 ⟨g₀ * g, n, by rw [map_mul, mul_assoc, ← heq]; group⟩
      unfold encodeTwoCopyRaw
      rw [ite_eq_right h1', dite_eq_right h2', ite_eq_right h1, dite_eq_right h2]

theorem encodeTwoCopyRaw_free (p : TwoCopy) :
    encodeTwoCopyRaw p ∈ FreeShiftF2Part := by
  intro k hk heq
  have htr : encodeTwoCopyRaw p k⁻¹ = true ∧ encodeTwoCopyRaw p (k⁻¹ * fgB) = true ∧
      encodeTwoCopyRaw p (k⁻¹ * fgB ^ (2 : ℤ)) = true := by
    have h0 := congrFun heq 1
    have h1 := congrFun heq fgB
    have h2 := congrFun heq (fgB ^ (2 : ℤ))
    have hmark := (encodeTwoCopyRaw_triple_true_iff p 1).mpr ⟨1, by simp⟩
    simp only [mul_one, one_mul] at h0 h1 h2 hmark
    exact ⟨h0.trans hmark.1, h1.trans hmark.2.1, h2.trans hmark.2.2⟩
  obtain ⟨g, hkg⟩ := (encodeTwoCopyRaw_triple_true_iff p k⁻¹).mp htr
  have hk_eq : k = ψ g⁻¹ := by
    have := congrArg Inv.inv hkg
    simpa [map_inv] using this
  have hsame : encodeTwoCopyRaw (twoCopyAction g⁻¹ p) = encodeTwoCopyRaw p := by
    funext h
    rw [← encodeTwoCopyRaw_equivariant g⁻¹ p h, ← hk_eq]
    exact congrFun heq h
  have hp_eq : twoCopyAction g⁻¹ p = p := by
    apply encodePoint_injective
    funext n
    have hn := congrFun hsame (fgB ^ (2 * (n : ℤ) + 4))
    have hd1 := encodeTwoCopyRaw_data (twoCopyAction g⁻¹ p) 1 n
    have hd2 := encodeTwoCopyRaw_data p 1 n
    simp only [map_one, one_mul, inv_one, Equiv.Perm.one_apply] at hd1 hd2
    rw [← hd1, ← hd2, hn]
  have hg1 : g⁻¹ = 1 := twoCopyAction_free g⁻¹ p hp_eq
  rw [hk_eq, hg1, map_one] at hk
  exact hk rfl

/-- Direct Borel embedding `encodeTwoCopy : TwoCopy → FreeShiftF2Space`. -/
def encodeTwoCopy (p : TwoCopy) : FreeShiftF2Space :=
  ⟨encodeTwoCopyRaw p, encodeTwoCopyRaw_free p⟩

theorem encodeTwoCopy_measurable : Measurable encodeTwoCopy := by
  refine Measurable.subtype_mk ?_
  refine Measurable.of_eval fun h => ?_
  unfold encodeTwoCopyRaw
  by_cases h1 : ∃ g : Γ, h = ψ g ∨ h = ψ g * fgB ∨ h = ψ g * fgB ^ (2 : ℤ)
  · simp only [h1, ↓reduceIte]; exact measurable_const
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ∃ (g : Γ) (n : ℕ), h = ψ g * fgB ^ (2 * (n : ℤ) + 4)
    · simp only [h2, ↓reduceDIte]
      exact (encodePoint_measurable _).comp (twoCopyAction_measurable _)
    · simp only [h2, ↓reduceDIte]; exact measurable_const

/-- Direct Borel reduction `twoCopyRel ≤_B F(F_2, 2)`. -/
theorem twoCopyRel_le_freeShiftF2 : BorelReducible twoCopyRel freeShiftF2Rel := by
  refine ⟨encodeTwoCopy, encodeTwoCopy_measurable, fun p q => ?_⟩
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨ψ g, Subtype.ext (funext fun h => ?_)⟩
    exact encodeTwoCopyRaw_equivariant g p h
  · rintro ⟨k, hk⟩
    have hfun : (fun h => encodeTwoCopyRaw p (k⁻¹ * h)) = encodeTwoCopyRaw q :=
      congrArg Subtype.val hk
    have htr : encodeTwoCopyRaw p k⁻¹ = true ∧ encodeTwoCopyRaw p (k⁻¹ * fgB) = true ∧
        encodeTwoCopyRaw p (k⁻¹ * fgB ^ (2 : ℤ)) = true := by
      have h0 := congrFun hfun 1
      have h1 := congrFun hfun fgB
      have h2 := congrFun hfun (fgB ^ (2 : ℤ))
      have hmark := (encodeTwoCopyRaw_triple_true_iff q 1).mpr ⟨1, by simp⟩
      simp only [mul_one, one_mul] at h0 h1 h2 hmark
      exact ⟨h0.trans hmark.1, h1.trans hmark.2.1, h2.trans hmark.2.2⟩
    obtain ⟨g, hkg⟩ := (encodeTwoCopyRaw_triple_true_iff p k⁻¹).mp htr
    have hk_eq : k = ψ g⁻¹ := by
      have := congrArg Inv.inv hkg
      simpa [map_inv] using this
    have hsame : encodeTwoCopyRaw (twoCopyAction g⁻¹ p) = encodeTwoCopyRaw q := by
      funext h
      rw [← encodeTwoCopyRaw_equivariant g⁻¹ p h, ← hk_eq]
      exact congrFun hfun h
    refine ⟨g⁻¹, ?_⟩
    apply encodePoint_injective
    funext n
    have hn := congrFun hsame (fgB ^ (2 * (n : ℤ) + 4))
    have hd1 := encodeTwoCopyRaw_data (twoCopyAction g⁻¹ p) 1 n
    have hd2 := encodeTwoCopyRaw_data q 1 n
    simp only [map_one, one_mul, inv_one, Equiv.Perm.one_apply] at hd1 hd2
    rw [← hd1, ← hd2, hn]

end TruthMines.Martin
