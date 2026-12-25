/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.TrailingBlock
public import Mathlib.Topology.Algebra.Group.Matrix

/-! # The line parabolic in actual general linear groups -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {R : Type*} [CommRing R] {n : ℕ}
local notation "G" => GeneralLinearGroup (Fin n) R
local notation "G₊" => GeneralLinearGroup (Fin (n+1)) R
local notation "V" => Fin n → R

/-- Extend the existing trailing matrix block to units over an arbitrary
commutative ring, in particular the actual adele ring. -/
def trailingBlockUnit (A : G) (b : V) (a : Rˣ) : G₊ :=
  ((Matrix.isUnit_iff_isUnit_det (trailingBlock A.val b (a:R))).mpr (by
    rw [trailingBlock_det]
    exact (GeneralLinearGroup.det A).isUnit.mul a.isUnit)).unit

@[simp] theorem trailingBlockUnit_val (A : G) (b : V) (a : Rˣ) :
    (trailingBlockUnit A b a).val = trailingBlock A.val b (a:R) :=
  by unfold trailingBlockUnit; exact IsUnit.unit_spec _

@[simp] theorem trailingBlockUnit_det (A : G) (b : V) (a : Rˣ) :
    GeneralLinearGroup.det (trailingBlockUnit A b a) = GeneralLinearGroup.det A * a := by
  apply Units.ext
  change (trailingBlockUnit A b a).val.det = A.val.det*(a:R)
  rw [trailingBlockUnit_val,trailingBlock_det]

theorem trailingBlockUnit_mul (A B : G) (u v : V) (a b : Rˣ) :
    trailingBlockUnit A u a * trailingBlockUnit B v b =
      trailingBlockUnit (A*B) (A.val *ᵥ v + (b:R) • u) (a*b) := by
  apply Units.ext
  simp only [Units.val_mul,trailingBlockUnit_val]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]

/-- The native parabolic coordinates, with the unipotent factor placed
on the left of the Levi. -/
def lineParabolicElement (A : G) (a : Rˣ) (u : V) : G₊ :=
  trailingBlockUnit A ((a:R) • u) a

@[simp] theorem lineParabolicElement_val (A : G) (a : Rˣ) (u : V) :
    (lineParabolicElement A a u).val = trailingBlock A.val ((a:R) • u) (a:R) :=
  trailingBlockUnit_val _ _ _

@[simp] theorem lineParabolicElement_det (A : G) (a : Rˣ) (u : V) :
    GeneralLinearGroup.det (lineParabolicElement A a u) = GeneralLinearGroup.det A*a :=
  trailingBlockUnit_det _ _ _

@[simp] theorem lineParabolicElement_one :
    lineParabolicElement (1:G) 1 0 = 1 := by
  apply Units.ext
  rw [lineParabolicElement_val]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply,Ne.symm (Fin.castSucc_ne_last _)]

theorem lineParabolicElement_mul (A B : G) (a b : Rˣ) (u v : V) :
    lineParabolicElement A a u * lineParabolicElement B b v =
      lineParabolicElement (A*B) (a*b) (u+(↑a⁻¹:R) • (A.val *ᵥ v)) := by
  rw [lineParabolicElement,lineParabolicElement,lineParabolicElement,trailingBlockUnit_mul]
  congr 1
  rw [Matrix.mulVec_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Units.val_mul]
  have h : (a:R)*(↑a⁻¹:R)=1 := a.val_inv
  calc
    _ = (a:R)*(b:R)*u i + ((a:R)*(↑a⁻¹:R))*(b:R)*(A.val*ᵥ v) i := by rw [h,one_mul]; ring
    _ = _ := by ring

theorem lineParabolicElement_inv (A : G) (a : Rˣ) (u : V) :
    (lineParabolicElement A a u)⁻¹ =
      lineParabolicElement A⁻¹ a⁻¹ (-(a:R) • (A⁻¹.val *ᵥ u)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [lineParabolicElement_mul,inv_mul_cancel,inv_mul_cancel]
  have h : -(a:R) • (A⁻¹.val *ᵥ u) + (a:R) • (A⁻¹.val *ᵥ u) = 0 := by
    rw [neg_smul,neg_add_cancel]
  rw [inv_inv,h,lineParabolicElement_one]

/-- The last row condition on the actual invertible matrix is sufficient:
its two diagonal blocks are units over the same ring. -/
theorem exists_lineParabolicElement (g : G₊)
    (hg : ∀ j : Fin n, g.val (Fin.last n) j.castSucc = 0) :
    ∃ (A : G) (a : Rˣ) (u : V), g = lineParabolicElement A a u := by
  let M : Matrix (Fin n) (Fin n) R := fun i j => g.val i.castSucc j.castSucc
  let b : V := fun i => g.val i.castSucc (Fin.last n)
  let c : R := g.val (Fin.last n) (Fin.last n)
  have hshape : g.val=trailingBlock M b c := by
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (trailingBlock_lowerRight M b c).symm
      | cast j => exact (hg j).trans (trailingBlock_lowerLeft M b c j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (trailingBlock_upperRight M b c i).symm
      | cast j => exact (trailingBlock_castSucc M b c i j).symm
  have hdet : IsUnit g.val.det := (GeneralLinearGroup.det g).isUnit
  rw [hshape,trailingBlock_det,IsUnit.mul_iff] at hdet
  let A : G := ((Matrix.isUnit_iff_isUnit_det M).mpr hdet.1).unit
  let a : Rˣ := hdet.2.unit
  have hA : A.val=M := IsUnit.unit_spec _
  have ha : (a:R)=c := IsUnit.unit_spec _
  refine ⟨A,a,(↑a⁻¹:R) • b,?_⟩
  apply Units.ext
  rw [lineParabolicElement_val,hA,smul_smul,show (a:R)*(↑a⁻¹:R)=1 from a.val_inv,one_smul,ha]
  exact hshape

/-- The genuine stabilizer of the last row line, represented by the
shared trailing matrix block, with no field assumption on the ring. -/
def lineParabolic (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GeneralLinearGroup (Fin (n+1)) R) where
  carrier := {g | ∀ j : Fin n, g.val (Fin.last n) j.castSucc = 0}
  one_mem' := by intro j; simp [Ne.symm (Fin.castSucc_ne_last j)]
  mul_mem' := by
    intro x y hx hy j
    change (∀ j : Fin n, x.val (Fin.last n) j.castSucc=0) at hx
    change (∀ j : Fin n, y.val (Fin.last n) j.castSucc=0) at hy
    change (x.val*y.val) (Fin.last n) j.castSucc = 0
    simp [Matrix.mul_apply,Fin.sum_univ_castSucc,hx,hy]
  inv_mem' := by
    intro x hx
    obtain ⟨A,a,u,rfl⟩ := exists_lineParabolicElement x hx
    intro j
    rw [lineParabolicElement_inv,lineParabolicElement_val,trailingBlock_lowerLeft]

theorem lineParabolicElement_mem (A : G) (a : Rˣ) (u : V) :
    lineParabolicElement A a u ∈ lineParabolic n R := by
  intro j
  rw [lineParabolicElement_val,trailingBlock_lowerLeft]

theorem lineParabolicElement_injective :
    Function.Injective (fun p : G × Rˣ × V => lineParabolicElement p.1 p.2.1 p.2.2) := by
  intro p q h
  rcases p with ⟨A,a,u⟩
  rcases q with ⟨B,b,v⟩
  have hval := congrArg Units.val h
  simp only [lineParabolicElement_val] at hval
  have hA : A=B := by
    apply Units.ext
    ext i j
    exact by simpa using congrArg (fun M => M i.castSucc j.castSucc) hval
  have ha : a=b := by
    apply Units.ext
    exact by simpa using congrArg (fun M => M (Fin.last n) (Fin.last n)) hval
  subst B
  subst b
  have hU : (a:R) • u=(a:R) • v := by
    funext i
    exact by simpa using congrArg (fun M => M i.castSucc (Fin.last n)) hval
  have hu := congrArg ((↑a⁻¹:R) • ·) hU
  rw [smul_smul,smul_smul,show (↑a⁻¹:R)*(a:R)=1 from a.inv_val,one_smul,one_smul] at hu
  subst v
  rfl

/-- Native Levi and additive unipotent coordinates give a bijection to
the actual line stabilizer subgroup. -/
def lineParabolicEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (GeneralLinearGroup (Fin n) R × Rˣ × (Fin n → R)) ≃ lineParabolic n R :=
  Equiv.ofBijective (fun p => ⟨lineParabolicElement p.1 p.2.1 p.2.2,
    lineParabolicElement_mem _ _ _⟩) ⟨fun _ _ h => lineParabolicElement_injective (congrArg Subtype.val h),
      fun g => by
        obtain ⟨A,a,u,he⟩ := exists_lineParabolicElement g.val g.property
        exact ⟨(A,a,u),Subtype.ext he.symm⟩⟩

@[simp] theorem lineParabolicEquiv_apply (p : G × Rˣ × V) :
    (lineParabolicEquiv n R p).val = lineParabolicElement p.1 p.2.1 p.2.2 := rfl

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R]

omit [IsTopologicalRing R] in
theorem isClosed_lineParabolic [T2Space R] : IsClosed (lineParabolic n R : Set G₊) := by
  change IsClosed {g : G₊ | ∀ j : Fin n, g.val (Fin.last n) j.castSucc=0}
  rw [show {g : G₊ | ∀ j : Fin n, g.val (Fin.last n) j.castSucc=0} =
    ⋂ j : Fin n, {g : G₊ | g.val (Fin.last n) j.castSucc=0} by ext g; simp]
  exact isClosed_iInter fun j => isClosed_eq (Units.continuous_val.matrix_elem _ _) continuous_const

omit [IsTopologicalRing R] in
private theorem continuous_trailingBlock {X : Type*} [TopologicalSpace X]
    {A : X→Matrix (Fin n) (Fin n) R} {b : X→V} {a : X→R}
    (hA : Continuous A) (hb : Continuous b) (ha : Continuous a) :
    Continuous (fun x => trailingBlock (A x) (b x) (a x)) := by
  apply continuous_matrix
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [trailingBlock_castSucc,trailingBlock_upperRight,trailingBlock_lowerLeft,trailingBlock_lowerRight]
  · exact ha
  · exact continuous_const
  · exact (continuous_apply _).comp hb
  · exact hA.matrix_elem _ _

theorem continuous_lineParabolicElement :
    Continuous (fun p : G×Rˣ×V => lineParabolicElement p.1 p.2.1 p.2.2) := by
  have ha : Continuous (fun p : G×Rˣ×V => (p.2.1:R)) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_snd)
  have hA : Continuous (fun p : G×Rˣ×V => p.1.val) := Units.continuous_val.comp continuous_fst
  have hu : Continuous (fun p : G×Rˣ×V => p.2.2) := continuous_snd.comp continuous_snd
  have hb : Continuous (fun p : G×Rˣ×V => (p.2.1:R) • p.2.2) := by
    exact ha.smul hu
  have h := continuous_trailingBlock hA hb ha
  apply Units.continuous_iff.mpr
  refine ⟨by simpa only [Function.comp_def,lineParabolicElement_val,Pi.smul_apply] using h,?_⟩
  let T : G×Rˣ×V→G×Rˣ×V := fun p => (p.1⁻¹,p.2.1⁻¹,-(p.2.1:R) • (p.1⁻¹.val *ᵥ p.2.2))
  have hInvA : Continuous (fun p : G×Rˣ×V => p.1⁻¹.val) :=
    Units.continuous_coe_inv.comp continuous_fst
  have hT : Continuous T := (continuous_fst.inv).prodMk
    (((continuous_fst.comp continuous_snd).inv).prodMk (ha.neg.smul (hInvA.matrix_mulVec hu)))
  simpa only [lineParabolicElement_inv,lineParabolicElement_val,Function.comp_def,T,Pi.smul_apply] using h.comp hT

/-- The actual block coordinate bijection is a homeomorphism, including
for the units topology of the adele ring. -/
def lineParabolicHomeomorph (n : ℕ) (R : Type*) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    (GeneralLinearGroup (Fin n) R × Rˣ × (Fin n → R)) ≃ₜ lineParabolic n R := by
  let e := lineParabolicEquiv n R
  let A (g : lineParabolic n R) := (e.symm g).1
  let a (g : lineParabolic n R) := (e.symm g).2.1
  let u (g : lineParabolic n R) := (e.symm g).2.2
  have hA (g : lineParabolic n R) (i j : Fin n) :
      (A g).val i j = g.val.val i.castSucc j.castSucc := by
    obtain ⟨p,rfl⟩ := e.surjective g
    simp [A,e]
  have hAi (g : lineParabolic n R) (i j : Fin n) :
      (A g)⁻¹.val i j = g.val⁻¹.val i.castSucc j.castSucc := by
    obtain ⟨p,rfl⟩ := e.surjective g
    simp [A,e,lineParabolicElement_inv]
  have ha (g : lineParabolic n R) :
      (a g:R) = g.val.val (Fin.last n) (Fin.last n) := by
    obtain ⟨p,rfl⟩ := e.surjective g
    simp [a,e]
  have hai (g : lineParabolic n R) :
      (↑(a g)⁻¹:R) = g.val⁻¹.val (Fin.last n) (Fin.last n) := by
    obtain ⟨p,rfl⟩ := e.surjective g
    simp [a,e,lineParabolicElement_inv]
  have hu (g : lineParabolic n R) (i : Fin n) :
      u g i = (↑(a g)⁻¹:R) * g.val.val i.castSucc (Fin.last n) := by
    obtain ⟨p,rfl⟩ := e.surjective g
    simp only [u,a,e,Equiv.symm_apply_apply,lineParabolicEquiv_apply,lineParabolicElement_val,
      trailingBlock_upperRight,Pi.smul_apply,smul_eq_mul]
    rw [← mul_assoc,show (↑p.2.1⁻¹:R)*(p.2.1:R)=1 from p.2.1.inv_val,one_mul]
  have hv : Continuous (fun g : lineParabolic n R => g.val.val) := Units.continuous_val.comp continuous_subtype_val
  have hvi : Continuous (fun g : lineParabolic n R => g.val⁻¹.val) := Units.continuous_coe_inv.comp continuous_subtype_val
  have hAc : Continuous A := Units.continuous_iff.mpr ⟨by
    apply continuous_matrix
    intro i j
    simpa only [Function.comp_def,hA] using hv.matrix_elem i.castSucc j.castSucc,by
    apply continuous_matrix
    intro i j
    simpa only [hAi] using hvi.matrix_elem i.castSucc j.castSucc⟩
  have hac : Continuous a := Units.continuous_iff.mpr ⟨by
    simpa only [Function.comp_def,ha] using hv.matrix_elem (Fin.last n) (Fin.last n),by
    simpa only [hai] using hvi.matrix_elem (Fin.last n) (Fin.last n)⟩
  have huc : Continuous u := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun g : lineParabolic n R => (↑(a g)⁻¹:R)) := Units.continuous_coe_inv.comp hac
    have hprod : Continuous (fun g : lineParabolic n R =>
      (↑(a g)⁻¹:R)*g.val.val i.castSucc (Fin.last n)) := hi.mul (hv.matrix_elem i.castSucc (Fin.last n))
    convert hprod using 1
    funext g
    exact hu g i
  exact ⟨e,continuous_lineParabolicElement.subtype_mk _,hAc.prodMk (hac.prodMk huc)⟩

end Topology

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
