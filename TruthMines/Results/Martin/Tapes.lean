module

public import TruthMines.Results.Martin.Law
public import Mathlib.Computability.PartrecCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Oracle computation by finite strings of binary triples -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


/- A point of X is read one column at a time. Coding the eight possible
letters in any fixed order gives the same computability notion, since every
lookup on a fixed finite set is primitive recursive. -/

abbrev Letter := Row → Bit
abbrev Tape := List Letter

scoped instance letterPrim : Primcodable Letter := Primcodable.ofEquiv _ (Fintype.equivFin Letter)
scoped instance bitPrim : Primcodable Bit := Primcodable.ofEquiv _ (Fintype.equivFin Bit)
scoped instance tapeMeas : MeasurableSpace Tape := ⊤
scoped instance tapeDiscrete : DiscreteMeasurableSpace Tape := ⟨fun _ => trivial⟩

/-- Finite switching among a fixed collection of programs. -/
theorem finite_switch {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {t : α → β} (ht : Primrec t) {s : Set β} (hs : s.Finite)
    {p : β → α → γ} (hp : ∀ b, Primrec (p b)) {q : α → γ} (hq : Primrec q) :
    Primrec (fun a => if t a ∈ s then p (t a) a else q a) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa
  | @insert b s hb _ ih =>
    refine (Primrec.ite (Primrec.eq.comp ht (Primrec.const b)) (hp b) ih).of_eq ?_
    intro a
    by_cases h : t a = b <;> simp [h]

theorem finite_pr {α β : Type} [Primcodable α] [Primcodable β] [Finite α] [Nonempty α]
    (f : α → β) : Primrec f := by
  simpa using finite_switch Primrec.id (finite_univ (α:=α)) (p:=fun b _ => f b)
    (fun b => Primrec.const (f b)) (Primrec.const (f (Classical.choice inferInstance)))

def col (x : X) (k : ℕ) : Letter := fun r => x r k
def read (x : X) (n : ℕ) : Tape := (List.range n).map (col x)

@[simp] theorem read_length (x : X) (n : ℕ) : (read x n).length = n := by simp [read]

@[simp] theorem read_get (x : X) {i n : ℕ} (h : i < (read x n).length) :
    (read x n)[i] = col x i := by simp [read]

theorem read_getD (x : X) {i n : ℕ} (h : i < n) :
    (read x n).getD i 0 = col x i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa)]
  simp

theorem read_take (x : X) {i n : ℕ} (h : i ≤ n) : (read x n).take i = read x i := by
  rw [read,← List.map_take,List.take_range,min_eq_left h]
  rfl

theorem read_eq {x y : X} {n : ℕ} : read x n = read y n ↔ trunc n x = trunc n y := by
  constructor
  · intro h
    funext r i
    have hh := congrArg (fun t : Tape => t.getD i.val 0) h
    simp only [read_getD _ i.isLt] at hh
    exact congrFun hh r
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [read_get,read_get]
    funext r
    exact congrFun (congrFun h r) ⟨i,by simpa using hi⟩

theorem measurable_read (n : ℕ) : Measurable (fun x => read x n) := by
  let f (z : Block n) := read (fun i j => if h : j < n then z i ⟨j,h⟩ else 0) n
  have he : (fun x => read x n) = f ∘ trunc n := by
    funext x
    apply read_eq.mpr
    ext i j
    simp [trunc,cut]
  rw [he]
  exact (measurable_of_countable f).comp (measurable_trunc n)

abbrev Program := {p : Tape → Tape // Primrec p}

theorem countable_pr {α β : Type} [Primcodable α] [Primcodable β] [Nonempty α] :
    Countable {p : α → β // Primrec p} := by
  let a := Classical.choice (inferInstance : Nonempty α)
  let f (p : {p : α → β // Primrec p}) (n : ℕ) :=
    Encodable.encode (p.val ((Encodable.decode (α:=α) n).getD a))
  have hf (p) : Primrec (f p) :=
    Primrec.encode.comp (p.property.comp
      (Primrec.option_getD.comp Primrec.decode (Primrec.const a)))
  let e (p) : {g : ℕ → ℕ // Computable g} := ⟨f p,(hf p).to_comp⟩
  have he : Function.Injective e := by
    intro p q h
    apply Subtype.ext
    funext x
    have hh : f p (Encodable.encode x) = f q (Encodable.encode x) :=
      congrFun (congrArg Subtype.val h) _
    simpa [f] using hh
  exact he.countable

instance : Countable Program := countable_pr

instance : Nonempty Program := ⟨⟨id,Primrec.id⟩⟩

end TruthMines.Results.Martin
