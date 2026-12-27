module

public import TruthMines.Core.RepresentationTheory.FiniteAdjoint.Cohomology
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actual adjoint first cohomology of SL₂(F₅)

An explicit cocycle attains the one-dimensional unipotent restriction
quotient. The polynomial formulas are checked in the actual matrix group,
and the resulting quotient is the native first cohomology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.RepresentationTheory.FiniteAdjoint

open Matrix CategoryTheory groupCohomology
open scoped Classical Matrix

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local notation "F5" => ZMod 5
local notation "G5" => SL2 (ZMod 5)
local notation "M5" => sl2 (ZMod 5)
local notation "U5" => upper (1 : ZMod 5)

attribute [local instance 100] LieRing.ofAssociativeRing

private def S5 : G5 := ⟨!![(0 : F5), -1; 1, 0], by decide⟩

private theorem upper_pow_nat (n : ℕ) : U5 ^ n = upper (n : F5) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,upper_add]

private def Uline (t : F5) : G5 := U5 ^ t.val

@[simp] private theorem Uline_coe (t : F5) :
    (Uline t : Matrix (Fin 2) (Fin 2) F5) = !![1,t;0,1] := by
  rw [Uline,upper_pow_nat,ZMod.natCast_zmod_val,upper_val]

private def Dline (t : F5) (ht : t ≠ 0) : G5 :=
  ⟨!![t,0;0,t⁻¹], by simp [Matrix.det_fin_two, ht]⟩

private theorem coe_G5_eta (g : G5) :
    (g : Matrix _ _ F5) = !![g 0 0, g 0 1; g 1 0, g 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem generated_by_S_U (g : G5) :
    g ∈ Subgroup.closure ({S5, U5} : Set G5) := by
  let H := Subgroup.closure ({S5, U5} : Set G5)
  have hS : S5 ∈ H := Subgroup.subset_closure (by simp)
  have hU : U5 ∈ H := Subgroup.subset_closure (by simp)
  have hu (t : F5) : Uline t ∈ H := H.pow_mem hU _
  have hinv₂ : (2 : F5)⁻¹ = 3 := (eq_inv_of_mul_eq_one_left
    (by decide : (3 : F5) * 2 = 1)).symm
  have hinv₃ : (3 : F5)⁻¹ = 2 := (eq_inv_of_mul_eq_one_left
    (by decide : (2 : F5) * 3 = 1)).symm
  have hinv₄ : (4 : F5)⁻¹ = 4 := (eq_inv_of_mul_eq_one_left
    (by decide : (4 : F5) * 4 = 1)).symm
  have hd₂ : Dline 2 (by decide) ∈ H := by
    have he : Dline 2 (by decide) = S5 * U5^2 * S5 * U5^3 * S5 * U5^2 := by
      apply Subtype.ext
      change !![(2 : F5),0;0,(2 : F5)⁻¹] = (S5 * U5^2 * S5 * U5^3 * S5 * U5^2).val
      rw [hinv₂]
      decide
    rw [he]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hS (H.pow_mem hU 2)) hS)
      (H.pow_mem hU 3)) hS) (H.pow_mem hU 2)
  have hd (t : F5) (ht : t ≠ 0) : Dline t ht ∈ H := by
    have hex : ∃ i : Fin 4, Dline t ht = (Dline 2 (by decide)) ^ (i : ℕ) := by
      fin_cases t
      · exact (ht rfl).elim
      · refine ⟨0, Subtype.ext ?_⟩
        change !![(1 : F5),0;0,(1 : F5)⁻¹] = ((Dline 2 (by decide))^0).val
        rw [inv_one, pow_zero]
        decide
      · refine ⟨1, ?_⟩
        change Dline 2 ht = (Dline 2 (by decide))^1
        rw [pow_one]
      · refine ⟨3, Subtype.ext ?_⟩
        change !![(3 : F5),0;0,(3 : F5)⁻¹] = ((Dline 2 (by decide))^3).val
        rw [hinv₃]
        have hdval : (Dline 2 (by decide)).val = !![(2 : F5),0;0,3] := by
          change !![(2 : F5),0;0,(2 : F5)⁻¹] = _
          rw [hinv₂]
        simp only [pow_succ, SpecialLinearGroup.coe_mul, hdval]
        decide
      · refine ⟨2, Subtype.ext ?_⟩
        change !![(4 : F5),0;0,(4 : F5)⁻¹] = ((Dline 2 (by decide))^2).val
        rw [hinv₄]
        have hdval : (Dline 2 (by decide)).val = !![(2 : F5),0;0,3] := by
          change !![(2 : F5),0;0,(2 : F5)⁻¹] = _
          rw [hinv₂]
        simp only [pow_succ, SpecialLinearGroup.coe_mul, hdval]
        decide
    obtain ⟨i, hi⟩ := hex
    rw [hi]
    exact H.pow_mem hd₂ _
  let a : F5 := g 0 0
  let b : F5 := g 0 1
  let c : F5 := g 1 0
  let d : F5 := g 1 1
  have hdet : a*d-b*c=1 := by
    have hd : (g : Matrix (Fin 2) (Fin 2) F5).det = 1 := g.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hg : (g : Matrix _ _ F5) = !![a,b;c,d] := coe_G5_eta g
  by_cases hc : c=0
  · have ha : a ≠ 0 := by
      intro h
      have hz : (0 : F5) = 1 := by simpa only [h,hc,mul_zero,zero_mul,sub_zero] using hdet
      exact zero_ne_one hz
    have hdd : d = a⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa only [hc,mul_zero,zero_mul,sub_zero,mul_comm] using hdet
    have he : g = Dline a ha * Uline (b/a) := by
      apply Subtype.ext
      change (g : Matrix _ _ F5) = (Dline a ha).val * (Uline (b/a)).val
      rw [hg, Uline_coe]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Dline, Matrix.mul_apply,Fin.sum_univ_two,hc,hdd] <;> field_simp <;> ring
    rw [he]
    exact H.mul_mem (hd a ha) (hu _)
  · have he : g = Uline (a/c) * S5 * Dline c hc * Uline (d/c) := by
      apply Subtype.ext
      change (g : Matrix _ _ F5) = (Uline (a/c)).val *
        S5.val * (Dline c hc).val * (Uline (d/c)).val
      rw [hg, Uline_coe, Uline_coe]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S5,Dline, Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;>
        first | linear_combination hdet | linear_combination -hdet | linear_combination 2*hdet | linear_combination -2*hdet
    rw [he]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hu _) hS) (hd c hc)) (hu _)

-- Explicit polynomial representative, checked against the two actual generators.
def adjCocycleMatrix (a b c d : F5) : Matrix (Fin 2) (Fin 2) F5 :=
  let x := 2*b*d + 2*a*c + 3*b^2*d^2 + 2*a^2*c^2 + b^3*c*d^2 + 4*a^2*b*c^3
  let y := 2 + 3*b^2 + 3*a^2 + 3*b^3*d + a^3*c + 2*b^4*c*d + 3*a^3*b*c^2
  let z := 3 + 2*d^2 + 2*c^2 + 4*a*b + 2*b*d^3 + 3*c^3*d^3 + b^2*c*d^3
  !![x,y;z,-x]

private theorem adjCocycleMatrix_stepU :
    ∀ a b c d : F5, a*d-b*c=1 →
      adjCocycleMatrix a (a+b) c (c+d) =
        adjCocycleMatrix a b c d +
          !![a,b;c,d] * adjCocycleMatrix 1 1 0 1 * !![d,-b;-c,a] := by
  decide

private theorem adjCocycleMatrix_stepS :
    ∀ a b c d : F5, a*d-b*c=1 →
      adjCocycleMatrix b (-a) d (-c) =
        adjCocycleMatrix a b c d +
          !![a,b;c,d] * adjCocycleMatrix 0 (-1) 1 0 * !![d,-b;-c,a] := by
  decide

/-- An explicit nontrivial adjoint cocycle candidate on the actual finite matrix group. -/
def adjointCocycle5 (g : G5) : M5 :=
  ⟨adjCocycleMatrix (g 0 0) (g 0 1) (g 1 0) (g 1 1), by
    change Matrix.trace (adjCocycleMatrix (g 0 0) (g 0 1) (g 1 0) (g 1 1)) = 0
    simp [adjCocycleMatrix,Matrix.trace,Fin.sum_univ_two]⟩

private theorem adjointCocycle5_one : adjointCocycle5 1 = 0 := by
  apply Subtype.ext
  decide

private theorem adjointCocycle5_mulU (g : G5) :
    adjointCocycle5 (g*U5) = adjointCocycle5 g + adjoint g (adjointCocycle5 U5) := by
  apply Subtype.ext
  let a : F5 := g 0 0
  let b : F5 := g 0 1
  let c : F5 := g 1 0
  let d : F5 := g 1 1
  have hdet : a*d-b*c=1 := by
    have hd : (g : Matrix (Fin 2) (Fin 2) F5).det = 1 := g.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hg : (g : Matrix _ _ F5) = !![a,b;c,d] := coe_G5_eta g
  have hi : (g⁻¹ : G5).1 = !![d,-b;-c,a] := by
    rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hprod : (g*U5 : G5).1 = !![a,a+b;c,c+d] := by
    change g.val * (U5).val = _
    rw [hg,upper_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  change adjCocycleMatrix ((g*U5 : G5).1 0 0) ((g*U5 : G5).1 0 1)
    ((g*U5 : G5).1 1 0) ((g*U5 : G5).1 1 1) =
    adjCocycleMatrix a b c d + g.1 * adjCocycleMatrix 1 1 0 1 * (g⁻¹ : G5).val
  rw [hprod,hg,hi]
  exact adjCocycleMatrix_stepU a b c d hdet

private theorem adjointCocycle5_mulS (g : G5) :
    adjointCocycle5 (g*S5) = adjointCocycle5 g + adjoint g (adjointCocycle5 S5) := by
  apply Subtype.ext
  let a : F5 := g 0 0
  let b : F5 := g 0 1
  let c : F5 := g 1 0
  let d : F5 := g 1 1
  have hdet : a*d-b*c=1 := by
    have hd : (g : Matrix (Fin 2) (Fin 2) F5).det = 1 := g.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hg : (g : Matrix _ _ F5) = !![a,b;c,d] := coe_G5_eta g
  have hi : (g⁻¹ : G5).1 = !![d,-b;-c,a] := by
    rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hprod : (g*S5 : G5).1 = !![b,-a;d,-c] := by
    change (g : Matrix _ _ F5) * S5.val = _
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S5,Matrix.mul_apply,Fin.sum_univ_two]
  change adjCocycleMatrix ((g*S5 : G5).1 0 0) ((g*S5 : G5).1 0 1)
    ((g*S5 : G5).1 1 0) ((g*S5 : G5).1 1 1) =
    adjCocycleMatrix a b c d + g.1 * adjCocycleMatrix 0 (-1) 1 0 * (g⁻¹ : G5).val
  rw [hprod,hg,hi]
  exact adjCocycleMatrix_stepS a b c d hdet

/-- The polynomial representative is a crossed homomorphism on all of SL₂(F₅). -/
theorem adjointCocycle5_mul (g h : G5) :
    adjointCocycle5 (g*h) = adjointCocycle5 g + adjoint g (adjointCocycle5 h) := by
  let C := adjointCocycle5
  let ρ := adjoint (k := F5)
  let Good : Subgroup G5 :=
    { carrier := {x | ∀ y : G5, C (y*x) = C y + ρ y (C x)}
      one_mem' := by
        intro x
        change C (x*1) = C x + ρ x (C 1)
        rw [mul_one, show C 1 = 0 from adjointCocycle5_one,map_zero,add_zero]
      mul_mem' := by
        intro x y hx hy g'
        change C (g'*(x*y)) = C g' + ρ g' (C (x*y))
        rw [← mul_assoc, hy (g'*x), hx g', map_mul, Module.End.mul_apply, hy x, map_add]
        abel
      inv_mem' := by
        intro x hx g'
        change C (g'*x⁻¹) = C g' + ρ g' (C x⁻¹)
        have h₁ := hx x⁻¹
        rw [inv_mul_cancel, show C 1 = 0 from adjointCocycle5_one] at h₁
        have hm : ρ x⁻¹ (C x) = - C x⁻¹ := by
          apply eq_neg_iff_add_eq_zero.mpr
          rw [add_comm]
          exact h₁.symm
        have h₂ := hx (g'*x⁻¹)
        rw [mul_assoc, inv_mul_cancel, mul_one, map_mul, Module.End.mul_apply,hm,map_neg] at h₂
        rw [h₂]
        abel }
  have hle : Subgroup.closure ({S5,U5} : Set G5) ≤ Good := by
    apply (Subgroup.closure_le Good).2
    intro x hx
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx
    · exact adjointCocycle5_mulS
    · have he : x = U5 := Set.mem_singleton_iff.mp hx
      rw [he]
      exact adjointCocycle5_mulU
  exact hle (generated_by_S_U h) g

/-- The standard adjoint action as an actual Mathlib representation. -/
abbrev adjointRep5 : Rep F5 G5 := adjointRep F5

/-- Nontrivial class representative in the native complex. -/
def adjointNativeCocycle5 : cocycles₁ adjointRep5 :=
  ⟨adjointCocycle5, (mem_cocycles₁_iff _).mpr fun g h => by
    change adjointCocycle5 (g*h) = adjoint g (adjointCocycle5 h) + adjointCocycle5 g
    rw [adjointCocycle5_mul, add_comm]⟩

def lowerLeftEvaluation : cocycles₁ adjointRep5 →ₗ[F5] F5 where
  toFun z := (z U5).1 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nativeH1π_surjective :
    Function.Surjective (H1π adjointRep5).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- The image of the upper-root differential consists exactly of trace-zero
matrices whose lower-left entry is zero. -/
theorem exists_upper_adj_sub_self_iff (X : M5) :
    (∃ Y : M5, adjoint U5 Y - Y = X) ↔ X.val 1 0 = 0 := by
  have htr : X.val 0 0 + X.val 1 1 = 0 := by
    have h : Matrix.trace X.val = 0 := X.property
    simpa [Matrix.trace,Fin.sum_univ_two] using h
  constructor
  · rintro ⟨Y,hY⟩
    have h := congrArg (fun Z : M5 => Z.val 1 0) hY
    change (adjoint U5 Y).val 1 0 - Y.val 1 0 = X.val 1 0 at h
    rw [adjoint_upper_apply] at h
    simpa using h.symm
  · intro hX
    let c : F5 := - (3 : F5) * (X.val 0 1 + X.val 0 0)
    let Y : M5 := ⟨!![c,0;X.val 0 0,-c], by
      change Matrix.trace (!![c,0;X.val 0 0,-c] : Matrix (Fin 2) (Fin 2) F5) = 0
      simp [Matrix.trace,Fin.sum_univ_two]⟩
    refine ⟨Y,Subtype.ext ?_⟩
    change (adjoint U5 Y).val - Y.val = X.val
    rw [adjoint_upper_apply]
    have h6 : (6 : F5) = 1 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y,c,hX]
    all_goals first | linear_combination -htr | linear_combination htr | linear_combination (X.val 0 1 + X.val 0 0)*h6

theorem lowerLeftEvaluation_ann_coboundaries :
    LinearMap.ker (H1π adjointRep5).hom ≤ LinearMap.ker lowerLeftEvaluation := by
  intro z hz
  have h : H1π adjointRep5 z = 0 := hz
  obtain ⟨m, hm⟩ := (H1π_eq_zero_iff z).mp h
  let m' : M5 := m
  have hmU := congrFun hm U5
  change adjoint U5 m' - m' = z U5 at hmU
  exact (exists_upper_adj_sub_self_iff (z U5)).mp ⟨m', hmU⟩

/-- Lower-left inertia evaluation descends to the actual cohomology group. -/
def adjointH1Inertia5 : H1 adjointRep5 →ₗ[F5] F5 :=
  (H1π adjointRep5).hom.liftOfSurjective nativeH1π_surjective
    ⟨lowerLeftEvaluation, lowerLeftEvaluation_ann_coboundaries⟩

@[simp] theorem adjointH1Inertia5_apply (z : cocycles₁ adjointRep5) :
    adjointH1Inertia5 (H1π adjointRep5 z) = (z U5).1 1 0 :=
  LinearMap.equivOfSurjective_apply nativeH1π_surjective lowerLeftEvaluation_ann_coboundaries

/-- A class vanishes exactly when its lower-left evaluation at the upper
transvection vanishes, by prime-to-characteristic restriction. -/
theorem adjointH1Inertia5_eq_zero_iff (x : H1 adjointRep5) :
    adjointH1Inertia5 x = 0 ↔ x = 0 := by
  refine H1_induction_on (C := fun y => adjointH1Inertia5 y = 0 ↔ y = 0) x ?_
  intro z
  rw [adjointH1Inertia5_apply]
  constructor
  · intro hz
    obtain ⟨m,hm⟩ := (exists_upper_adj_sub_self_iff (z U5)).mpr hz
    have hc (g h : G5) : z (g*h) = z g + adjoint g (z h) := by
      change z (g*h) = z g + adjointRep5.ρ g (z h)
      rw [(mem_cocycles₁_iff z).mp z.prop,add_comm]
    have hp (n : ℕ) : z (U5^n) = adjoint (U5^n) m - m := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, hc,ih,← hm,map_sub,map_mul,Module.End.mul_apply]
        abel
    have hz' (t : F5) : z (upper t) = adjoint (upper t) m - m := by
      simpa only [upper_pow_nat,ZMod.natCast_zmod_val] using hp t.val
    exact h1_eq_zero_of_upper_coboundary z m hz'
  · intro h
    have hh := congrArg adjointH1Inertia5 h
    rw [adjointH1Inertia5_apply,map_zero] at hh
    exact hh

/-- The adjoint first cohomology over the field of order five is one-dimensional,
with the explicit inertia evaluation as its coordinate. -/
def adjointH1Inertia5Equiv : H1 adjointRep5 ≃ₗ[F5] F5 :=
  LinearEquiv.ofBijective adjointH1Inertia5 (by
    constructor
    · intro x y h
      apply sub_eq_zero.mp
      apply (adjointH1Inertia5_eq_zero_iff _).mp
      rw [map_sub,h,sub_self]
    · intro t
      refine ⟨t • H1π adjointRep5 adjointNativeCocycle5, ?_⟩
      rw [map_smul, adjointH1Inertia5_apply]
      have h₁ : (adjointNativeCocycle5 U5).1 1 0 = 1 := by
        change adjCocycleMatrix 1 1 0 1 1 0 = 1
        decide
      rw [h₁, smul_eq_mul, mul_one])

end TruthMines.Core.RepresentationTheory.FiniteAdjoint
