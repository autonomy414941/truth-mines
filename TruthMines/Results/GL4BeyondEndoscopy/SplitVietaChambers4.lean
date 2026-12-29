-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SplitVietaJacobian4
public import TruthMines.Results.GL4BeyondEndoscopy.SplitTorusOrbitalNK4
public import Mathlib.Data.Finset.Sort

/-! # The twenty-four genuine regular split chambers

Each strict ordering of the four signed roots gives one bijective real
Vieta chart onto the same regular split coefficient region. -/

@[expose] public noncomputable section
set_option autoImplicit false

open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
open Matrix Polynomial MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3 → ℝ
local notation "V4" => Fin 4 → ℝ

def splitRootDomain4 : Set V3 := {u | u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0}

def splitRootChamber4 (ε : ℝ) (σ : Equiv.Perm (Fin 4)) : Set V3 :=
  {u | u ∈ splitRootDomain4 ∧ StrictMono (splitRoots4 ε u ∘ σ)}

def splitRegularRootDomain4 (ε : ℝ) : Set V3 :=
  {u | u ∈ splitRootDomain4 ∧ Function.Injective (splitRoots4 ε u)}

theorem isOpen_splitRootDomain4 : IsOpen splitRootDomain4 := by
  exact ((isClosed_eq (continuous_apply 0) continuous_const).isOpen_compl.inter
    ((isClosed_eq (continuous_apply 1) continuous_const).isOpen_compl.inter
      (isClosed_eq (continuous_apply 2) continuous_const).isOpen_compl))

theorem continuousOn_splitRoots4 (ε : ℝ) :
    ContinuousOn (splitRoots4 ε) splitRootDomain4 := by
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact (continuous_apply 0).continuousOn
  · exact (continuous_apply 1).continuousOn
  · exact (continuous_apply 2).continuousOn
  · change ContinuousOn (splitFourthRoot4 ε) splitRootDomain4
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀
    · exact (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2)).continuousOn
    · intro u hu
      exact mul_ne_zero (mul_ne_zero hu.1 hu.2.1) hu.2.2

theorem isOpen_splitRootChamber4 (ε : ℝ) (σ : Equiv.Perm (Fin 4)) :
    IsOpen (splitRootChamber4 ε σ) := by
  let T : Set V4 := {r | StrictMono (r ∘ σ)}
  have hT : IsOpen T := by
    have he : T = ⋂ i : Fin 4, ⋂ j : Fin 4, ⋂ _ : i < j,
        {r | r (σ i) < r (σ j)} := by ext r; simp [T,StrictMono]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _) (continuous_apply _)
  exact (continuousOn_splitRoots4 ε).isOpen_inter_preimage isOpen_splitRootDomain4 hT

/-- A finite list of distinct roots can be sorted by a permutation. -/
theorem exists_strictMono_rootPerm4 (r : V4) (hr : Function.Injective r) :
    ∃ σ : Equiv.Perm (Fin 4), StrictMono (r ∘ σ) := by
  let S := Finset.univ.image r
  have hS : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hr,Finset.card_univ,Fintype.card_fin]
  let e : Fin 4 ≃ S := Equiv.ofBijective
    (fun i => ⟨r i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => hr (congrArg Subtype.val h),
      fun ⟨y,hy⟩ => by
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hy
        exact ⟨i,Subtype.ext hi⟩⟩
  let σ : Equiv.Perm (Fin 4) := (S.orderIsoOfFin hS).toEquiv.trans e.symm
  refine ⟨σ,?_⟩
  have h (i : Fin 4) : r (σ i) = S.orderEmbOfFin hS i := by
    change (e (e.symm (S.orderIsoOfFin hS i))).val = (S.orderIsoOfFin hS i).val
    rw [e.apply_symm_apply]
  intro i j hij
  change r (σ i) < r (σ j)
  rw [h,h]
  exact (S.orderEmbOfFin hS).strictMono hij

theorem splitRootChamber4_regular (ε : ℝ) (σ : Equiv.Perm (Fin 4))
    {u : V3} (hu : u ∈ splitRootChamber4 ε σ) : u ∈ splitRegularRootDomain4 ε := by
  refine ⟨hu.1,?_⟩
  intro i j h
  have hh : (splitRoots4 ε u ∘ σ) (σ.symm i) = (splitRoots4 ε u ∘ σ) (σ.symm j) := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h
  exact σ.symm.injective (hu.2.injective hh)

theorem splitRegularRootDomain4_eq_iUnion (ε : ℝ) :
    splitRegularRootDomain4 ε = ⋃ σ : Equiv.Perm (Fin 4), splitRootChamber4 ε σ := by
  ext u
  rw [Set.mem_iUnion]
  constructor
  · intro hu
    obtain ⟨σ,hσ⟩ := exists_strictMono_rootPerm4 (splitRoots4 ε u) hu.2
    exact ⟨σ,hu.1,hσ⟩
  · rintro ⟨σ,hσ⟩
    exact splitRootChamber4_regular ε σ hσ

theorem pairwise_disjoint_splitRootChamber4 (ε : ℝ) :
    Pairwise (fun σ τ => Disjoint (splitRootChamber4 ε σ) (splitRootChamber4 ε τ)) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro u hu hv
  apply hστ
  have hr := (splitRootChamber4_regular ε σ hu).2
  have hss (p : Equiv.Perm (Fin 4)) :
      Set.range (splitRoots4 ε u ∘ p) = Set.range (splitRoots4 ε u) :=
    p.surjective.range_comp _
  have he := (hu.2.range_inj_of_wellFoundedLT hv.2).mp ((hss σ).trans (hss τ).symm)
  apply Equiv.ext
  intro i
  exact hr (congrFun he i)

def quarticRootPolynomial4 (r : V4) : ℝ[X] := ∏ i : Fin 4, (X - C (r i))

theorem quarticRootPolynomial4_perm (r : V4) (σ : Equiv.Perm (Fin 4)) :
    quarticRootPolynomial4 (r ∘ σ) = quarticRootPolynomial4 r := by
  exact Equiv.prod_comp σ (fun i => X - C (r i))

theorem quarticRootPolynomial4_range (r : V4) :
    Set.range r = {x | (quarticRootPolynomial4 r).eval x = 0} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq,quarticRootPolynomial4,eval_prod,eval_sub,eval_X,eval_C,
    Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
  exact exists_congr fun _ => eq_comm

theorem splitRoots4_prod (ε : ℝ) (u : V3) (hu : u ∈ splitRootDomain4) :
    ∏ i : Fin 4, splitRoots4 ε u i = ε := by
  rw [Fin.prod_univ_four]
  change splitRootProduct4 u*splitFourthRoot4 ε u = ε
  unfold splitFourthRoot4
  have hp : splitRootProduct4 u ≠ 0 := mul_ne_zero (mul_ne_zero hu.1 hu.2.1) hu.2.2
  rw [mul_left_comm,mul_inv_cancel₀ hp,mul_one]

theorem splitVieta4_rootPolynomial (ε : ℝ) (u : V3) (hu : u ∈ splitRootDomain4) :
    quarticRootPolynomial4 (splitRoots4 ε u) = steinbergCharPoly 4 (splitVieta4 ε u) ε := by
  have h := steinbergCharPoly4_vieta (u 0) (u 1) (u 2) (splitFourthRoot4 ε u)
  have hp := splitRoots4_prod ε u hu
  rw [Fin.prod_univ_four] at hp
  rw [quarticRootPolynomial4,Fin.prod_univ_four]
  change (X-C (u 0))*(X-C (u 1))*(X-C (u 2))*(X-C (splitFourthRoot4 ε u)) = _
  rw [h]
  exact congrArg (steinbergCharPoly 4 (splitVieta4 ε u)) hp

private theorem splitVandermonde4_ne_zero (r : V4) (hr : Function.Injective r) :
    splitVandermonde4 r ≠ 0 := by
  unfold splitVandermonde4
  repeat apply mul_ne_zero
  all_goals apply sub_ne_zero.mpr; intro h; have hh := hr h; omega

theorem splitVieta4_regular_discriminant (ε : ℝ) (u : V3)
    (hu : u ∈ splitRegularRootDomain4 ε) : quarticDiscPoly (splitVieta4 ε u) ε ≠ 0 := by
  rw [splitVieta4_discriminant ε u hu.1]
  exact pow_ne_zero _ (splitVandermonde4_ne_zero _ hu.2)

theorem splitVieta4_injOn_chamber (ε : ℝ) (σ : Equiv.Perm (Fin 4)) :
    Set.InjOn (splitVieta4 ε) (splitRootChamber4 ε σ) := by
  intro u hu v hv huv
  have hpoly := (splitVieta4_rootPolynomial ε u hu.1).trans
    ((congrArg (fun b => steinbergCharPoly 4 b ε) huv).trans
      (splitVieta4_rootPolynomial ε v hv.1).symm)
  have hr : Set.range (splitRoots4 ε u) = Set.range (splitRoots4 ε v) := by
    rw [quarticRootPolynomial4_range,quarticRootPolynomial4_range,hpoly]
  have he := (hu.2.range_inj_of_wellFoundedLT hv.2).mp (by
    rw [σ.surjective.range_comp _,σ.surjective.range_comp _,hr])
  funext i
  have h := congrFun he (σ.symm i.castSucc)
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at h
  fin_cases i <;> exact h

theorem splitRootUnits4 (ε : ℝ) (hε : ε ≠ 0) (u : V3) (hu : u ∈ splitRootDomain4) :
    ∀ i : Fin 4, splitRoots4 ε u i ≠ 0 := by
  have hp : (∏ i : Fin 4, splitRoots4 ε u i) ≠ 0 := by rw [splitRoots4_prod ε u hu]; exact hε
  intro i hi
  exact hp (Finset.prod_eq_zero (Finset.mem_univ i) hi)

def splitRootUnitVector4 (ε : ℝ) (hε : ε ≠ 0) (u : V3) (hu : u ∈ splitRootDomain4) :
    Fin 4 → ℝˣ := fun i => Units.mk0 (splitRoots4 ε u i) (splitRootUnits4 ε hε u hu i)

theorem splitRootUnitVector4_charpoly (ε : ℝ) (hε : ε ≠ 0) (u : V3) (hu : u ∈ splitRootDomain4) :
    (splitTorusHom4 (splitRootUnitVector4 ε hε u hu)).val.charpoly = steinbergCharPoly 4 (splitVieta4 ε u) ε := by
  rw [← splitVieta4_rootPolynomial ε u hu,charpoly_splitTorusHom4,quarticRootPolynomial4,Fin.prod_univ_four]
  rfl

/-- Every chamber has exactly the actual regular split image. -/
theorem splitVieta4_image_chamber (ε : ℝ) (hε : ε ≠ 0) (σ : Equiv.Perm (Fin 4)) :
    splitVieta4 ε '' splitRootChamber4 ε σ = {b | IsSplitQuarticPoint b ε} := by
  ext b
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (isSplitQuarticPoint_of_splitTorus4 (splitVieta4_regular_discriminant ε u
      (splitRootChamber4_regular ε σ hu)) (splitTorusElement4 (splitRootUnitVector4 ε hε u hu.1))
      (splitRootUnitVector4_charpoly ε hε u hu.1)).1
  · intro hb
    obtain ⟨he,hrep,_,_,_⟩ := clause3_quarticSignature_partition (fun _ => 0) b ε hb.1 hε
    have ht : ∃ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b ε := by
      rcases hrep with ⟨_,h⟩|⟨hm,_⟩|⟨hl,_⟩
      · exact h
      · exact False.elim (he.1 ⟨hb,hm⟩)
      · exact False.elim (he.2.1 ⟨hb,hl⟩)
    obtain ⟨⟨_,d,rfl⟩,hd⟩ := ht
    let x : V4 := fun i => (d i:ℝ)
    have hx : quarticRootPolynomial4 x = steinbergCharPoly 4 b ε := by
      rwa [quarticRootPolynomial4,Fin.prod_univ_four,← charpoly_splitTorusHom4 d]
    have hx' := hx
    rw [quarticRootPolynomial4,Fin.prod_univ_four,steinbergCharPoly4_vieta] at hx'
    obtain ⟨hbc,hc⟩ := steinbergCharPoly4_inj hx'
    have hj : Function.Injective x := by
      have hp := hb.1
      rw [← hbc,← hc,quarticDiscPoly_vieta] at hp
      intro i j hij
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals dsimp [x] at hij ⊢; exfalso; apply hp; dsimp [x]; rw [hij]; ring
    obtain ⟨τ,hτ⟩ := exists_strictMono_rootPerm4 x hj
    let r : V4 := x ∘ τ ∘ σ.symm
    have hr : StrictMono (r ∘ σ) := by
      simpa [r,Function.comp_def] using hτ
    let u : V3 := fun i => r i.castSucc
    have hu : u ∈ splitRootDomain4 := ⟨(d _).ne_zero,(d _).ne_zero,(d _).ne_zero⟩
    have hprod : ∏ i, r i = ε := by
      change (∏ i, (x ∘ τ) (σ.symm i)) = ε
      rw [Equiv.prod_comp σ.symm,show (∏ i, (x ∘ τ) i) = ∏ i, x i from Equiv.prod_comp τ x,Fin.prod_univ_four,hc]
    have hru : splitRoots4 ε u = r := by
      funext i
      fin_cases i <;> try rfl
      rw [Fin.prod_univ_four] at hprod
      change ε*(r 0*r 1*r 2)⁻¹ = r 3
      rw [← hprod]
      have hp : r 0*r 1*r 2 ≠ 0 := mul_ne_zero (mul_ne_zero hu.1 hu.2.1) hu.2.2
      rw [mul_right_comm,mul_inv_cancel₀ hp,one_mul]
    refine ⟨u,⟨hu,by rwa [hru]⟩,?_⟩
    have hb' := splitVieta4_rootPolynomial ε u hu
    rw [hru,show r = (x ∘ τ) ∘ σ.symm from rfl,quarticRootPolynomial4_perm,quarticRootPolynomial4_perm,hx] at hb'
    exact (steinbergCharPoly4_inj hb').1.symm

end TruthMines.Results.GL4BeyondEndoscopy
