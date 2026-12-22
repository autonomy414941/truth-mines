module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Target
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Two stages on a whole word, with the high digit retained

The least significant position is 0. The outgoing transfer from
position i is read only at position i+1, not fed back into the choice
of any other transfer. At the two ends there is zero incoming transfer
and zero final interim digit. Keeping the high place gives the exact
untruncated integer sum, including negative sums.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition

variable {n : ℕ}

/-- The raw position-sum interval is exact: it is not an enlarged
domain beyond the sums of the allowed supplied digits. -/
theorem position_sums_exact {a b p : ℤ} (ha : 0≤a) (hb : 0≤b) :
    (∃ x y : Digit a b, p=x.val+y.val) ↔ -2*a≤p ∧ p≤2*b := by
  constructor
  · rintro ⟨x,y,rfl⟩
    have hx : -a≤x.val ∧ x.val≤b := x.property
    have hy : -a≤y.val ∧ y.val≤b := y.property
    omega
  · rintro ⟨hl,hu⟩
    let x := max (-a) (p-b)
    let y := p-x
    have hxlo : -a≤x := le_max_left _ _
    have hxhi : x≤b := max_le (by omega) (by omega)
    have hylo : -a≤y := by dsimp [y]; have : x≤p+a := max_le (by omega) (by omega); omega
    have hyhi : y≤b := by dsimp [y]; have : p-b≤x := le_max_right _ _; omega
    exact ⟨⟨x,hxlo,hxhi⟩,⟨y,hylo,hyhi⟩,by dsimp [y]; omega⟩

/-- The two-stage rule stated using the actual two supplied digits. -/
def TwoStageOnDigits (r a b l u : ℤ) (t : ℤ→ℤ) : Prop :=
  0≤l ∧ l≤a ∧ 0≤u ∧ u≤b ∧ ∀ x y : Digit a b,
    let p := x.val+y.val
    (-l≤t p) ∧ t p≤u ∧
      ∀ q : ℤ, -l≤q → q≤u → -a≤p-r*t p+q ∧ p-r*t p+q≤b

/-- The interval condition is exactly the condition tested on actual
supplied digit pairs and every allowed incoming transfer. -/
theorem twoStage_iff_supplied_pairs {r a b l u : ℤ} {t : ℤ→ℤ} (ha : 0≤a) (hb : 0≤b) :
    TwoStage r a b l u t ↔ TwoStageOnDigits r a b l u t := by
  constructor
  · rintro ⟨hl,hla,hu,hub,h⟩
    refine ⟨hl,hla,hu,hub,fun x y => ?_⟩
    have hp := (position_sums_exact ha hb).mp ⟨x,y,rfl⟩
    exact h _ hp.1 hp.2
  · rintro ⟨hl,hla,hu,hub,h⟩
    refine ⟨hl,hla,hu,hub,fun p hp hp' => ?_⟩
    obtain ⟨x,y,rfl⟩ := (position_sums_exact ha hb).mpr ⟨hp,hp'⟩
    exact h x y

/-- Exact signed numerical interpretation, least significant digit first. -/
def value (r : ℤ) (p : Fin n → ℤ) : ℤ := ∑ i : Fin n, r^i.val*p i

def interimAt (r : ℤ) (t : ℤ → ℤ) (p : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
  Fin.lastCases (motive := fun _ => ℤ) 0 (fun j => p j-r*t (p j)) i

def incomingAt (t : ℤ → ℤ) (p : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
  Fin.cases (motive := fun _ => ℤ) 0 (fun j => t (p j)) i

def output (r : ℤ) (t : ℤ → ℤ) (p : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
  interimAt r t p i + incomingAt t p i

/-- Cancellation of each transfer is against the next radix weight,
not against a digit of the same weight. -/
theorem output_value (r : ℤ) (t : ℤ → ℤ) (p : Fin n → ℤ) :
    value r (output r t p) = value r p := by
  simp only [value,output,mul_add,Finset.sum_add_distrib]
  have a :
      (∑ i : Fin (n+1), r^i.val * interimAt r t p i) =
        ∑ j : Fin n, r^j.val*(p j-r*t (p j)) := by
    rw [Fin.sum_univ_castSucc]
    simp [interimAt]
  have b :
      (∑ i : Fin (n+1), r^i.val * incomingAt t p i) =
        ∑ j : Fin n, r^(j.val+1)*t (p j) := by
    rw [Fin.sum_univ_succ]
    simp [incomingAt]
  rw [a,b,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem output_in_range {r a b l u : ℤ} {t : ℤ→ℤ}
    (h : TwoStage r a b l u t) (p : Fin n → ℤ)
    (hp : ∀ i, -2*a≤p i ∧ p i≤2*b) (i : Fin (n+1)) :
    output r t p i ∈ Set.Icc (-a) b := by
  obtain ⟨hl,hla,hu,hub,h⟩ := h
  have carry (j : Fin (n+1)) : -l≤incomingAt t p j ∧ incomingAt t p j≤u := by
    induction j using Fin.cases with
    | zero => exact ⟨by simpa [incomingAt] using (show -l≤0 by omega),by simpa [incomingAt] using hu⟩
    | succ k =>
      simpa [incomingAt] using
        (show -l≤t (p k) ∧ t (p k)≤u from
          ⟨(h (p k) (hp k).1 (hp k).2).1,(h (p k) (hp k).1 (hp k).2).2.1⟩)
  induction i using Fin.lastCases with
  | last =>
    have hc := carry (Fin.last n)
    change -a≤output r t p (Fin.last n) ∧ output r t p (Fin.last n)≤b
    simp only [output,interimAt,Fin.lastCases_last,zero_add]
    omega
  | cast j =>
    have hc := carry j.castSucc
    simpa [output,interimAt] using (h (p j) (hp j).1 (hp j).2).2.2 _ hc.1 hc.2

/-- Produce actual bounded digits from the two originally supplied words. -/
def addWords {r a b l u : ℤ} {t : ℤ→ℤ} (h : TwoStage r a b l u t)
    (x y : Fin n → Digit a b) (i : Fin (n+1)) : Digit a b :=
  ⟨output r t (fun j => (x j).val+(y j).val) i,
    output_in_range h _ (fun j => by
      have hx := (x j).property
      have hy := (y j).property
      change -a≤(x j).val ∧ (x j).val≤b at hx
      change -a≤(y j).val ∧ (y j).val≤b at hy
      omega) i⟩

theorem addWords_value {r a b l u : ℤ} {t : ℤ→ℤ} (h : TwoStage r a b l u t)
    (x y : Fin n → Digit a b) :
    value r (fun i => (addWords h x y i).val) =
      value r (fun i => (x i).val) + value r (fun i => (y i).val) := by
  change value r (output r t (fun j => (x j).val+(y j).val)) = _
  rw [output_value]
  simp only [value,mul_add,Finset.sum_add_distrib]

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
