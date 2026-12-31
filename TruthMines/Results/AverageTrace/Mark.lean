module

public import TruthMines.Results.AverageTrace.Window

/-!
# Reading a triangular state at a marked letter
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

abbrev MarkOn (ι : Type) := ι → List ι → ℂ
abbrev Mark := MarkOn Sym

variable {ι : Type} {x y w : List ι} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {P Q : MarkOn ι}

structure Pairing (x y : List ι) (N d : ℕ) : Prop where
  left : x.length = N
  right : y.length = N
  proper : d < N
  split : splitAt x y d

def reflected (P : MarkOn ι) : MarkOn ι := fun u x => conj (P u x)

variable [Inhabited ι]

def readAt (P : MarkOn ι) (x : List ι) (i : ℕ) := P (x[i]?.getD default) (x.take i)

lemma readAt_prefix (P : MarkOn ι) (x : List ι) (h : i < j) :
    readAt P (x.take j) i = readAt P x i := by
  simp only [readAt,List.getElem?_take,ite_eq_left h,List.take_take,Nat.min_eq_left h.le]

lemma readAt_common (h : splitAt x y d) (P : MarkOn ι) (hi : i < d) :
    readAt P x i = readAt P y i := by
  rw [← readAt_prefix P x hi,h.1,readAt_prefix P y hi]

lemma readAt_append (P : MarkOn ι) (x y : List ι) (hi : i < x.length) :
    readAt P (x++y) i = readAt P x i := by
  simp [readAt,List.getElem?_append_left hi,List.take_append_of_le_length hi.le]

@[simp] lemma readAt_last (P : MarkOn ι) (x : List ι) (b : ι) :
    readAt P (x++[b]) x.length = P b x := by simp [readAt]

def past (P : MarkOn ι) (z : ℂ) (x : List ι) :=
  ∑ i ∈ range x.length, z^(x.length-i)*readAt P x i

lemma past_append (P : MarkOn ι) (z : ℂ) (x : List ι) (b : ι) :
    past P z (x++[b]) = z * past P z x + z * P b x := by
  rw [past,List.length_append,List.length_singleton,sum_range_succ,readAt_last,
    show x.length+1-x.length = 1 by omega,pow_one,past,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ht := mem_range.mp hi
  rw [readAt_append P x _ ht,show x.length+1-i = x.length-i+1 by omega,pow_succ',mul_assoc]

def totalMark (z : ℂ) (P : MarkOn ι) (x : List ι) :=
  ∑ i ∈ range x.length, z^i*readAt P x i

lemma total_append (z : ℂ) (P : MarkOn ι) (x : List ι) (b : ι) :
    totalMark z P (x++[b]) = 1*totalMark z P x + 1*weighted z (P b) x := by
  rw [totalMark,List.length_append,List.length_singleton,sum_range_succ,readAt_last,
    one_mul,one_mul,weighted,totalMark]
  exact congrArg (· + z^x.length * P b x) (sum_congr rfl fun i hi => by
    rw [readAt_append P x _ (mem_range.mp hi)])

/-- A class of allowable marks for the latest-letter induction. A second
deletion direction can impose extra conditions on top of the triangular
state bound. Only the closures below are used in a scale change. -/
class Marks (ι : Type) [Inhabited ι] where
  accept : ℝ → ℝ → ℕ → MarkOn ι → Prop
  state {a δ : ℝ} {r : ℕ} {P : MarkOn ι} : accept a δ r P → ∀ u, State a δ r (P u)
  one (a δ : ℝ) : accept a δ 0 (fun _ _ => 1)
  weaken {a b δ : ℝ} {r R : ℕ} {P : MarkOn ι} :
    accept a δ r P → 0 ≤ b → b ≤ a → 0 ≤ δ → r ≤ R → accept b δ R P
  mul {a δ : ℝ} {r s : ℕ} {P Q : MarkOn ι} : accept a δ r P → accept a δ s Q → 0 ≤ a → 0 ≤ δ →
    accept a δ (r+s) (fun u x => P u x*Q u x)
  reflect {a δ : ℝ} {r : ℕ} {P : MarkOn ι} : accept a δ r P → accept a δ r (reflected P)
  history {a δ : ℝ} {r : ℕ} {P : MarkOn ι} {z : ℂ} :
    accept a δ r P → 0 ≤ a → 0 ≤ δ → Disk a δ 1 z → ∀ flag : Bool,
    accept a δ (r+1) (fun u x => (1/2)*past P z x + (if flag then 1/2 else 0)*P u x)

lemma state_past (hp : ∀ u, State a δ r (P u)) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hz : Disk a δ 1 z) :
    State a δ (r+1) (past P z) := by
  refine State.step (f := AverageTrace.past P z) (hz.weaken ha le_rfl hδ (by omega : 1 ≤ r+1))
    (by simp [AverageTrace.past]) ?_
  intro b
  have ht : ‖z/4^r‖ ≤ 1 := by
    rw [norm_div,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
    exact (div_le_one (by positivity)).mpr ((hz.unit ha).trans (one_le_pow₀ (by norm_num)))
  convert (hp b).scale ht using 1
  funext x
  rw [past_append]
  ring

instance binaryMarks : Marks Sym where
  accept a δ r P := ∀ u, State a δ r (P u)
  state h := h
  one _ _ _ := .scalar norm_one.le
  weaken h ha hb hδ hr u := (h u).weaken ha hb hδ hr
  mul h h' ha hδ u := (h u).mul (h' u) ha hδ
  reflect h u := (h u).conjugate
  history h ha hδ hz flag u := by
    apply State.mix (state_past h ha hδ hz) ((h u).weaken ha le_rfl hδ (Nat.le_succ _))
    split <;> norm_num

variable [Marks ι]

def Live (a δ : ℝ) (r : ℕ) (P : MarkOn ι) := Marks.accept a δ r P

lemma Live.weaken (h : Live a δ r P) (ha : 0 ≤ b) (hb : b ≤ a) (hδ : 0 ≤ δ) (hr : r ≤ R) :
    Live b δ R P := Marks.weaken h ha hb hδ hr

lemma Live.mul (h : Live a δ r P) (h' : Live a δ s Q) (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Live a δ (r+s) (fun u x => P u x*Q u x) := Marks.mul h h' ha hδ

lemma Live.reflected (h : Live a δ r P) : Live a δ r (reflected P) :=
  Marks.reflect h

lemma Live.bound (h : Live a δ r P) (H : Room p a δ R N B) (hr : r ≤ R)
    (hx : x.length ≤ N) (i : ℕ) : ‖readAt P x i‖ ≤ B^r :=
  (Marks.state h _).bound H hr (by rw [List.length_take]; omega)

lemma Live.forget (h : Live a δ r P) (H : Room p a δ R N B) (hr : r ≤ R)
    (hx : x.length ≤ N) (hi : k+i ≤ x.length) :
    ‖readAt P x (k+i) - readAt P (x.drop k) i‖ ≤ B^(r+1)*exp (-a*i) := by
  rw [readAt,readAt,List.getElem?_drop,List.take_add]
  have hh := (Marks.state h (x[k+i]?.getD default)).forget H hr
    (w := x.take k) (x := (x.drop k).take i)
    (by rw [List.length_take,List.length_take,List.length_drop]; omega)
  rwa [List.length_take,List.length_drop,Nat.min_eq_left (by omega : i ≤ x.length-k)] at hh

end

end TruthMines.Results.AverageTrace
