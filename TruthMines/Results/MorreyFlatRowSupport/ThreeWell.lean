module

public import TruthMines.Results.MorreyFlatRowSupport.TreeRigidity
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! A three-well determinant measure with no rank-one pair, completed by a
six-leaf tree in a half-plane that excludes the common intersection of the
three original determinant zero lines. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport.ThreeWell

def a : Mat₂ := !![1,0;0,1]
def b : Mat₂ := !![0,1;-1,-4]
def c : Mat₂ := !![-1,-1;1,3]
def u : Mat₂ := !![0,0;-1,(-8/5)]
def v : Mat₂ := !![0,0;(5/11),(27/11)]
def z : Mat₂ := !![0,0;0,-1]

private def b' : Mat₂ := !![0,(1/6);-1,-2]
private def c' : Mat₂ := !![(-1/12),(-1/12);(1/2),(5/2)]
private def bc : Mat₂ := !![(-1/18),0;0,1]
private def abc : Mat₂ := !![0,0;0,1]

/-- This actual cylinder excludes the point (−1,1) common to the three
zero lines of the original atoms relative to their row barycentre. -/
def domain : Set Mat₂ := {X | X 1 1 < 3 * X 1 0 + 2}

def original : AtomicMass := Finsupp.single a 1 + (Finsupp.single b 1 + Finsupp.single c 1)
def flatCorrection : AtomicMass :=
  Finsupp.single u 5 + (Finsupp.single v 11 + Finsupp.single z 19)

/-- In particular no two distinct matrices of the original support can be
the two children of a terminal nontrivial rank-one split. -/
theorem no_pair : (a-b).det = 6 ∧ (a-c).det = -3 ∧ (b-c).det = -3 := by
  norm_num [a,b,c, Matrix.det_fin_two]

theorem determinant_balance : a.det + b.det + c.det = 0 ∧ a+b+c = 0 := by
  constructor
  · norm_num [a,b,c,Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [a,b,c]

private def separatedWells : Set Mat₂ :=
  {X | X = a ∨ X = b ∨ X = c ∨ X = 0}

private theorem separatedWells_rigid : ∀ X ∈ separatedWells, ∀ Y ∈ separatedWells,
    (X-Y).det = 0 → X = Y := by
  rintro X (rfl|rfl|rfl|rfl) Y (rfl|rfl|rfl|rfl) h
  all_goals first | rfl | (exfalso; norm_num [a,b,c,Matrix.det_fin_two] at h)

/-- Even adding arbitrarily much correcting mass at the prescribed
barycentre does not produce a finite tree. Thus a correction concentrated
at a single point cannot work for this example: its barycentre would
require that point to be zero. -/
theorem no_central_correction (t m : ℝ) :
    ¬ FiniteLaminate domain m 0 (original + Finsupp.single 0 t) := by
  classical
  intro T
  have hs : ∀ X ∈ (original + Finsupp.single 0 t).support, X ∈ separatedWells := by
    intro X hX
    by_contra he
    change ¬ (X=a ∨ X=b ∨ X=c ∨ X=0) at he
    push_neg at he
    have hx := Finsupp.mem_support_iff.mp hX
    apply hx
    simp [original,Finsupp.add_apply,Finsupp.single_eq_of_ne' (Ne.symm he.1),
      Finsupp.single_eq_of_ne' (Ne.symm he.2.1),
      Finsupp.single_eq_of_ne' (Ne.symm he.2.2.1),Finsupp.single_eq_of_ne' (Ne.symm he.2.2.2)]
  obtain ⟨_,h⟩ := T.single_of_rigid_support separatedWells separatedWells_rigid hs
  have ev := congrArg (fun μ : AtomicMass => μ a) h
  have ab : b ≠ a := by intro H; have e := congrFun (congrFun H 0) 0; norm_num [a,b] at e
  have ac : c ≠ a := by intro H; have e := congrFun (congrFun H 0) 0; norm_num [a,c] at e
  have az : (0:Mat₂) ≠ a := by intro H; have e := congrFun (congrFun H 0) 0; norm_num [a] at e
  simp [original,Finsupp.add_apply,Finsupp.single_eq_of_ne' ab,Finsupp.single_eq_of_ne' ac,
    Finsupp.single_eq_of_ne' az] at ev

private macro "well_simp" : tactic =>
  `(tactic| norm_num [a,b,c,u,v,z,b',c',bc,abc,domain,Matrix.det_fin_two])

private macro "well_matrix" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;> well_simp))

/-- Explicit kernel-checkable finite tree with original mass three,
correction mass thirty-five, prescribed barycentre zero and nonparallel
nonhorizontal transport moves inside the half-plane. -/
theorem completed : FiniteLaminate domain 38 0 (original + flatCorrection) := by
  have B : FiniteLaminate domain (1+5) b' (Finsupp.single b 1 + Finsupp.single u 5) :=
    .join (.leaf _ (by well_simp) _ (by norm_num)) (.leaf _ (by well_simp) _ (by norm_num))
      (by well_simp) (by well_simp) (by well_matrix)
  have C : FiniteLaminate domain (1+11) c' (Finsupp.single c 1 + Finsupp.single v 11) :=
    .join (.leaf _ (by well_simp) _ (by norm_num)) (.leaf _ (by well_simp) _ (by norm_num))
      (by well_simp) (by well_simp) (by well_matrix)
  have BC := FiniteLaminate.join (C := bc) B C (by well_simp) (by well_simp) (by well_matrix)
  have ABC := FiniteLaminate.join (C := abc)
    (.leaf a (by well_simp) (1:ℝ) (by norm_num)) BC (by well_simp) (by well_simp) (by well_matrix)
  have T := FiniteLaminate.join (C := (0:Mat₂)) ABC
    (.leaf z (by well_simp) (19:ℝ) (by norm_num)) (by well_simp) (by well_simp) (by well_matrix)
  convert T using 1 <;> first | norm_num | (unfold original flatCorrection; abel)

end TruthMines.Results.MorreyFlatRowSupport.ThreeWell
end
