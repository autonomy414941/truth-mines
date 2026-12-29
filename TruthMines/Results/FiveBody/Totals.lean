module

public import TruthMines.Results.FiveBody.InnerMap
public import TruthMines.Results.FiveBody.Virial

/-!
# Full conserved quantities in an arbitrary order of the five labels
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

def kineticTerm (a : ℝ) (z : PairPhase) := (a/2)*‖z.2‖^2
def potentialTerm (a b : ℝ) (x y : PairPhase) := a*b*newton (y.1-x.1)
def spinTerm (a : ℝ) (z : PairPhase) := a • spin z.1 z.2
def mixedTerm (a : ℝ) (z : PairPhase) := a * ⟪z.1,z.2⟫

lemma potential_swap (a b : ℝ) (x y : PairPhase) :
    potentialTerm b a y x = potentialTerm a b x y := by
  unfold potentialTerm newton
  rw [norm_sub_rev,mul_comm b a]

@[simp] lemma potential_self (a : ℝ) (x : PairPhase) : potentialTerm a a x x = 0 := by
  simp [potentialTerm,newton]

def fiveTerms {A : Type*} [Add A] (f : ℝ → PairPhase → A) (m : Masses) (z : Bundle) :=
  f m.pair.a z.1.1 + f m.pair.b z.1.2 + f m.third z.2.1 +
    f m.outer.a z.2.2.1 + f m.outer.b z.2.2.2

def tenTerms (m : Masses) (z : Bundle) : ℝ :=
  let v := potentialTerm
  let a := z.1.1
  let b := z.1.2
  let c := z.2.1
  let d := z.2.2.1
  let e := z.2.2.2
  v m.pair.a m.pair.b a b + v m.pair.a m.third a c + v m.pair.b m.third b c +
    v m.pair.a m.outer.a a d + v m.pair.b m.outer.a b d + v m.third m.outer.a c d +
    v m.pair.a m.outer.b a e + v m.pair.b m.outer.b b e + v m.third m.outer.b c e +
    v m.outer.a m.outer.b d e

def energy (m : Masses) (z : Bundle) := fiveTerms kineticTerm m z + tenTerms m z

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (e : Fin 5 ≃ ι)

include hw in
lemma terms_eq {A : Type*} [AddCommMonoid A] (f : ℝ → PairPhase → A) (z : FullPhase ι) :
    fiveTerms f (labelMasses w hw e) (pack e z) = ∑ i, f (w i) (z.1 i,z.2 i) := by
  rw [← e.sum_comp]
  simp [fiveTerms,labelMasses,pack,Fin.sum_univ_succ,add_assoc]

lemma sum_ten (a b c d e : ℝ) (A B C D E : PairPhase) :
    (∑ i : Fin 5, ∑ j : Fin 5, potentialTerm (![a,b,c,d,e] i) (![a,b,c,d,e] j)
      (![A,B,C,D,E] i) (![A,B,C,D,E] j)) / 2 =
      potentialTerm a b A B + potentialTerm a c A C + potentialTerm b c B C +
      potentialTerm a d A D + potentialTerm b d B D + potentialTerm c d C D +
      potentialTerm a e A E + potentialTerm b e B E + potentialTerm c e C E +
      potentialTerm d e D E := by
  simp [Fin.sum_univ_succ]
  rw [potential_swap a b A B,potential_swap a c A C,potential_swap b c B C,
    potential_swap a d A D,potential_swap b d B D,potential_swap c d C D,
    potential_swap a e A E,potential_swap b e B E,potential_swap c e C E,potential_swap d e D E]
  ring

include hw in
lemma potential_eq (z : FullPhase ι) :
    tenTerms (labelMasses w hw e) (pack e z) = potential w z.1 := by
  let f (i j : ι) := potentialTerm (w i) (w j) (z.1 i,z.2 i) (z.1 j,z.2 j)
  change _ = (∑ i, ∑ j, f i j)/2
  have he : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f (e i) (e j) := by
    rw [← e.sum_comp (fun i => ∑ j, f i j)]
    exact Finset.sum_congr rfl fun i _ => (e.sum_comp (f (e i))).symm
  rw [he]
  let g (i : Fin 5) : PairPhase := (z.1 (e i),z.2 (e i))
  have hm : (fun i => w (e i)) = ![w (e 0),w (e 1),w (e 2),w (e 3),w (e 4)] := by
    funext i; fin_cases i <;> rfl
  have hg : g = ![g 0,g 1,g 2,g 3,g 4] := by funext i; fin_cases i <;> rfl
  change _ = (∑ i, ∑ j, potentialTerm ((fun k => w (e k)) i) ((fun k => w (e k)) j)
    (g i) (g j))/2
  rw [hm,hg,sum_ten]
  rfl

include hw in
lemma energy_eq (z : FullPhase ι) :
    energy (labelMasses w hw e) (pack e z) = totalEnergy w z.1 z.2 := by
  rw [energy,terms_eq, potential_eq]
  rfl

end PhaseChange
end TruthMines.FiveBody
