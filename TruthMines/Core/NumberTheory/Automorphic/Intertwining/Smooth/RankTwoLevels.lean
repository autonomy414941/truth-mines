/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Simple
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RootExpansion
public import Mathlib.Topology.LocallyConstant.Algebra

/-! # The actual rank-two Iwahori and deeper compact levels -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix Metric Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped Topology


variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G₂" => FinitePlaceGL 2 v
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "B₂" => upperBorel (F := Fv) 2
local notation "O" => Place.subring (Place.fin v)

theorem rankTwoIntegralEntryNorm (g : K₂) (a b : Fin 2) : ‖g.val.val a b‖ ≤ 1 := by
  have hg : g.val ∈ integralSubgroup 2 (Place.fin v).subring := g.property
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff] at hg
  exact Local.mem_integers.mp (hg.1 a b)

private theorem rankTwoDetNorm_le (g : K₂) : ‖g.val.val.det‖ ≤ 1 := by
  rw [Matrix.det_fin_two,sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg,norm_mul,norm_mul]
  exact max_le
    ((mul_le_of_le_one_right (norm_nonneg _) (rankTwoIntegralEntryNorm v g 1 1)).trans
      (rankTwoIntegralEntryNorm v g 0 0))
    ((mul_le_of_le_one_right (norm_nonneg _) (rankTwoIntegralEntryNorm v g 1 0)).trans
      (rankTwoIntegralEntryNorm v g 0 1))

theorem rankTwoDetNorm (g : K₂) : ‖g.val.val.det‖ = 1 := by
  refine (rankTwoDetNorm_le v g).antisymm ?_
  have he : ‖(g⁻¹).val.val.det‖ * ‖g.val.val.det‖ = 1 := by
    change ‖((g.val⁻¹).det : Fv)‖ * ‖(g.val.det : Fv)‖ = 1
    rw [← norm_mul,← Units.val_mul,← map_mul,inv_mul_cancel,map_one,Units.val_one,norm_one]
  exact he ▸ mul_le_of_le_one_left (norm_nonneg _) (rankTwoDetNorm_le v g⁻¹)

theorem lowerLeftInv (g : G₂) :
    (g⁻¹).val 1 0 = g.val.det⁻¹ * (-g.val 1 0) := by
  have h : (g⁻¹).val = g.val.det⁻¹ • g.val.adjugate := by
    rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
  rw [h,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_fin_two]
  rfl

theorem lowerLeftInv_norm (g : K₂) : ‖(g⁻¹).val.val 1 0‖ = ‖g.val.val 1 0‖ := by
  change ‖(g.val⁻¹).val 1 0‖ = _
  rw [lowerLeftInv v g.val,norm_mul,norm_inv,norm_neg,rankTwoDetNorm v g,inv_one,one_mul]

def rankTwoOpenLevel (m : ℕ) : OpenSubgroup K₂ := by
  let r := v.step⁻¹^m
  have hr : 0 < r := pow_pos (inv_pos.mpr v.step_pos) _
  let H : Subgroup K₂ :=
    { carrier := {g | ‖g.val.val 1 0‖ ≤ r}
      one_mem' := by change ‖(1 : Matrix (Fin 2) (Fin 2) Fv) 1 0‖ ≤ r; simp [hr.le]
      mul_mem' := by
        intro g h hg hh
        change ‖g.val.val 1 0‖ ≤ r at hg
        change ‖h.val.val 1 0‖ ≤ r at hh
        change ‖(g.val.val*h.val.val) 1 0‖ ≤ r
        rw [Matrix.mul_apply,Fin.sum_univ_two]
        apply (IsUltrametricDist.norm_add_le_max _ _).trans
        rw [norm_mul,norm_mul]
        exact max_le
          (mul_le_of_le_one_right (norm_nonneg _) (rankTwoIntegralEntryNorm v h 0 0) |>.trans hg)
          (mul_le_of_le_one_left (norm_nonneg _) (rankTwoIntegralEntryNorm v g 1 1) |>.trans hh)
      inv_mem' := by
        intro g hg
        change ‖(g⁻¹).val.val 1 0‖ ≤ r
        rwa [lowerLeftInv_norm v g] }
  refine ⟨H,?_⟩
  have hm : Continuous (fun g : K₂ => (g.val.val : Matrix (Fin 2) (Fin 2) Fv)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hc₀ : Continuous (fun A : Matrix (Fin 2) (Fin 2) Fv => A 1 0) :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 2))
  have hc := hc₀.comp hm
  have hpre : (H : Set K₂) = (fun g : K₂ => g.val.val 1 0) ⁻¹' closedBall 0 r := by
    ext g
    change ‖g.val.val 1 0‖ ≤ r ↔ dist (g.val.val 1 0) 0 ≤ r
    rw [dist_zero_right]
  change IsOpen (H : Set K₂)
  rw [hpre]
  exact (IsUltrametricDist.isOpen_closedBall (0 : Fv) hr.ne').preimage hc

@[simp] theorem mem_rankTwoOpenLevel (m : ℕ) (g : K₂) :
    g ∈ rankTwoOpenLevel v m ↔ ‖g.val.val 1 0‖ ≤ v.step⁻¹^m := by
  change ‖g.val.val 1 0‖ ≤ v.step⁻¹^m ↔ _
  rfl

theorem rankTwoLeadingUnit (m : ℕ) (hm : 1 ≤ m) (g : K₂) (hg : g ∈ rankTwoOpenLevel v m) :
    ‖g.val.val 1 1‖ = 1 := by
  apply (rankTwoIntegralEntryNorm v g 1 1).antisymm
  by_contra! hd
  have hi : v.step⁻¹ < 1 := inv_lt_one_of_one_lt₀ v.one_lt_step
  have hc : ‖g.val.val 1 0‖ < 1 := by
    have hp : (v.step⁻¹)^m < (v.step⁻¹)^0 :=
      pow_right_strictAnti₀ (inv_pos.mpr v.step_pos) hi (by omega)
    exact ((mem_rankTwoOpenLevel v m g).1 hg).trans_lt (by simpa using hp)
  have hn : ‖g.val.val.det‖ < 1 := by
    rw [Matrix.det_fin_two,sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_neg,norm_mul,norm_mul,max_lt_iff]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (rankTwoIntegralEntryNorm v g 0 0)).trans_lt hd,
      (mul_le_of_le_one_left (norm_nonneg _) (rankTwoIntegralEntryNorm v g 0 1)).trans_lt hc⟩
  rw [rankTwoDetNorm v g] at hn
  exact (lt_irrefl _ hn).elim

end

section

open Matrix Metric Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped Topology


variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G₂" => FinitePlaceGL 2 v
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "B₂" => upperBorel (F := Fv) 2
local notation "O" => Place.subring (Place.fin v)
local notation "s₂" => Equiv.swap (0 : Fin 2) 1

theorem rankTwoSimple : IsSimpleRoot (0 : Fin 2) 1 := rfl

def compactSwap : K₂ :=
  ⟨Gn.perm Fv s₂,perm_mem_finitePlaceIntegralSubgroup v s₂⟩

private theorem compactSwap_inv : (compactSwap v)⁻¹ = compactSwap v := by
  apply Subtype.ext
  change (Gn.perm Fv s₂)⁻¹ = Gn.perm Fv s₂
  rw [← map_inv]
  rfl

def upperIntegral (x : O) : K₂ :=
  ⟨(upperTransvection rankTwoSimple.lt x.val).val,
    transvection_mem_integralSubgroup O rankTwoSimple.lt.ne x.property⟩

theorem smallerThanOne_norm_le_step_inv {x : Fv} (hx : ‖x‖ < 1) : ‖x‖ ≤ v.step⁻¹ := by
  by_cases h0 : x = 0
  · simp [h0,inv_nonneg.mpr v.step_pos.le]
  · obtain ⟨k,hk⟩ := v.norm_eq_step h0
    have hm := zpow_right_strictMono₀ v.one_lt_step
    have hk' : k < 0 := hm.lt_iff_lt.mp (by simpa [← hk] using hx)
    calc
      ‖x‖ = v.step^k := hk
      _ ≤ v.step^(-1 : ℤ) := hm.monotone (by omega)
      _ = _ := by rw [_root_.zpow_neg_one]

theorem rankTwoBorel_of_bottomLeft_zero (g : G₂) (h : g.val 1 0 = 0) :
    g ∈ B₂ := by
  have h' : (g⁻¹).val 1 0 = 0 := by rw [lowerLeftInv v g,h,neg_zero,mul_zero]
  change g ∈ (Matrix.blockTriangularSubsemiring Fv (id : Fin 2 → Fin 2)).toSubmonoid.units
  rw [Submonoid.mem_units_iff]
  constructor
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact h | simp at hab
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact h' | simp at hab

@[simp] theorem upperIntegral_mem_firstLevel (x : O) : upperIntegral v x ∈ rankTwoOpenLevel v 1 := by
  rw [mem_rankTwoOpenLevel]
  change ‖Matrix.transvection 0 1 x.val 1 0‖ ≤ v.step⁻¹^1
  simp [Matrix.transvection,v.step_pos.le]

@[simp] theorem lowerIntegral_mem_level_iff (x : O) (m : ℕ) :
    lowerIntegral v rankTwoSimple x ∈ rankTwoOpenLevel v m ↔ ‖x.val‖ ≤ v.step⁻¹^m := by
  rw [mem_rankTwoOpenLevel]
  change ‖Matrix.transvection 1 0 x.val 1 0‖ ≤ v.step⁻¹^m ↔ _
  simp [Matrix.transvection]

/-- An integral matrix in the mth level is an integral Borel matrix followed by
a lower transvection in the mth uniformizer ball. -/
theorem factorRankTwoLevel (m : ℕ) (hm : 1 ≤ m) (g : K₂) (hg : g ∈ rankTwoOpenLevel v m) :
    ∃ (b : B₂) (x : O), b.val ∈ K₂ ∧ ‖x.val‖ ≤ v.step⁻¹^m ∧
      g.val = b.val*(lowerIntegral v rankTwoSimple x).val := by
  have hd := rankTwoLeadingUnit v m hm g hg
  have hdn : g.val.val 1 1 ≠ 0 := by
    intro hn
    rw [hn,norm_zero] at hd
    exact zero_ne_one hd
  have hc := (mem_rankTwoOpenLevel v m g).1 hg
  let y : Fv := g.val.val 1 0 / g.val.val 1 1
  have he : ‖y‖ = ‖g.val.val 1 0‖ := by simp [y,norm_div,hd]
  have hy : ‖y‖ ≤ v.step⁻¹^m := he.le.trans hc
  let x : O := ⟨y,Local.mem_integers.mpr (he.le.trans (rankTwoIntegralEntryNorm v g 1 0))⟩
  let L := lowerIntegral v rankTwoSimple x
  let b := g*L⁻¹
  have hb : b.val ∈ B₂ := by
    apply rankTwoBorel_of_bottomLeft_zero v
    change ((g.val.val : Matrix (Fin 2) (Fin 2) Fv) * Matrix.transvection (1 : Fin 2) (0 : Fin 2) (-y)) 1 0 = 0
    rw [Matrix.mul_transvection_apply_same]
    dsimp [y]
    field_simp
    ring
  refine ⟨⟨b.val,hb⟩,x,b.property,hy,?_⟩
  change g.val = (g.val*L.val⁻¹)*L.val
  simp [mul_assoc]

/-- The complement of the first level has the other integral Bruhat cell:
its right H₁ coset is represented by the Weyl element modulo left Borel units. -/
theorem factorRankTwoNonFirst (g : K₂) (hg : g ∉ rankTwoOpenLevel v 1) :
    ∃ (b : B₂) (x : O), b.val ∈ K₂ ∧
      g.val = b.val*((compactSwap v)*(upperIntegral v x)).val := by
  have hc : ‖g.val.val 1 0‖ = 1 := by
    apply (rankTwoIntegralEntryNorm v g 1 0).antisymm
    by_contra! hcl
    exact hg ((mem_rankTwoOpenLevel v 1 g).2 (by simpa using smallerThanOne_norm_le_step_inv v hcl))
  have hcn : g.val.val 1 0 ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hc
    exact zero_ne_one hc
  let y : Fv := g.val.val 1 1 / g.val.val 1 0
  have he : ‖y‖ = ‖g.val.val 1 1‖ := by simp [y,norm_div,hc]
  let x : O := ⟨y,Local.mem_integers.mpr (he.le.trans (rankTwoIntegralEntryNorm v g 1 1))⟩
  let a := (compactSwap v)*(upperIntegral v x)
  let b := g*a⁻¹
  have hb : b.val ∈ B₂ := by
    apply rankTwoBorel_of_bottomLeft_zero v
    have heq : b = g*(upperIntegral v x)⁻¹*(compactSwap v) := by
      rw [show b = g*((compactSwap v)*(upperIntegral v x))⁻¹ by rfl,_root_.mul_inv_rev,compactSwap_inv,mul_assoc]
    rw [heq]
    change (((g.val.val : Matrix (Fin 2) (Fin 2) Fv) * Matrix.transvection (0 : Fin 2) (1 : Fin 2) (-y)) * (Gn.perm Fv s₂).val) 1 0 = 0
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp only [Gn.perm_apply,Equiv.swap_apply_left,Fin.zero_ne_one,ite_false,ite_true,mul_zero,mul_one,zero_add]
    rw [Matrix.mul_transvection_apply_same]
    dsimp [y]
    field_simp
    ring
  refine ⟨⟨b.val,hb⟩,x,b.property,?_⟩
  change g.val = (g.val*a.val⁻¹)*a.val
  simp [mul_assoc]

end

section

open Matrix Metric Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped Topology Classical


variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G₂" => FinitePlaceGL 2 v
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "B₂" => upperBorel (F := Fv) 2

private theorem rankTwoLevel_anti : Antitone (fun m => (rankTwoOpenLevel v m : Set K₂)) := by
  intro m l hml g hg
  have hs : v.step⁻¹ < 1 := inv_lt_one_of_one_lt₀ v.one_lt_step
  exact (mem_rankTwoOpenLevel v m g).2 (((mem_rankTwoOpenLevel v l g).1 hg).trans
    ((pow_right_strictAnti₀ (inv_pos.mpr v.step_pos) hs).antitone hml))

private theorem rankTwoLevel_intersection {g : K₂}
    (hg : ∀ m : ℕ, g ∈ rankTwoOpenLevel v (m+1)) : g.val ∈ B₂ := by
  apply rankTwoBorel_of_bottomLeft_zero v
  by_contra! hn
  have hGn : 0 < ‖g.val.val 1 0‖ := norm_pos_iff.2 hn
  have hs : v.step⁻¹ < 1 := inv_lt_one_of_one_lt₀ v.one_lt_step
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hGn hs
  have hd : ‖g.val.val 1 0‖ ≤ v.step⁻¹^m :=
    (mem_rankTwoOpenLevel v m g).1 (rankTwoLevel_anti v (Nat.le_succ m) (hg m))
  exact hm.not_ge hd

/-- The actual nested rank-two levels approach the integral upper Borel. -/
theorem rankTwoLevels_cofinal (V : Set K₂) (hV : IsOpen V)
    (hB : ∀ g : K₂, g.val ∈ B₂ → g ∈ V) :
    ∃ m : ℕ, 1 ≤ m ∧ (rankTwoOpenLevel v m : Set K₂) ⊆ V := by
  by_contra! hneg
  have : CompactSpace K₂ :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact 2 v)
  let T (m : ℕ) := (rankTwoOpenLevel v (m+1) : Set K₂) ∩ Vᶜ
  have hclosed (m : ℕ) : IsClosed (T m) :=
    (rankTwoOpenLevel v (m+1)).isClosed.inter hV.isClosed_compl
  have hn (m : ℕ) : (T m).Nonempty := Set.not_subset.mp (hneg (m+1) (by omega))
  have hs (m : ℕ) : T (m+1) ⊆ T m :=
    Set.inter_subset_inter (rankTwoLevel_anti v (by omega)) (fun _ h => h)
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hs hn (hclosed 0).isCompact hclosed
  have hc : g.val ∈ B₂ := rankTwoLevel_intersection v (fun m => ((Set.mem_iInter.1 hg) m).1)
  exact ((Set.mem_iInter.1 hg) 0).2 (hB g hc)

def leftStabilizer (ψ : compactPictureSpace (n := 2) v) : Subgroup K₂ where
  carrier := {g | ∀ k : K₂, ψ.val (g*k) = ψ.val k}
  one_mem' _ := by simp
  mul_mem' {g g'} hg hg' k := by rw [mul_assoc,hg,hg']
  inv_mem' {g} hg k := by simpa [← mul_assoc] using (hg (g⁻¹*k)).symm

private theorem leftStabilizer_isOpen (ψ : compactPictureSpace (n := 2) v) :
    IsOpen (leftStabilizer v ψ : Set K₂) := by
  have : CompactSpace K₂ :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact 2 v)
  have hLC : IsLocallyConstant ψ.val := ψ.property.1
  have hnear (k : K₂) (_ : k ∈ (Set.univ : Set K₂)) :
      ∀ᶠ p : K₂ × K₂ in 𝓝 ((1 : K₂),k), ψ.val (p.1*p.2) = ψ.val p.2 := by
    have hc : Continuous (fun p : K₂ × K₂ => p.1*p.2) := continuous_fst.mul continuous_snd
    have h1 := (hLC.comp_continuous hc).eventually_eq ((1:K₂),k)
    have h2 := (hLC.comp_continuous continuous_snd).eventually_eq ((1:K₂),k)
    simp only [Function.comp_apply,one_mul] at h1 h2
    filter_upwards [h1,h2] with p p1 p2 using p1.trans p2.symm
  have hu : ∀ᶠ a : K₂ in 𝓝 1, ∀ k ∈ (Set.univ : Set K₂), ψ.val (a*k) = ψ.val k :=
    isCompact_univ.eventually_forall_of_forall_eventually (P := fun a k =>
      ψ.val (a*k) = ψ.val k) hnear
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : K₂))
  filter_upwards [hu] with k hk
  exact fun a => hk a (Set.mem_univ _)

theorem rankTwoCompact_left_level (ψ : compactPictureSpace (n := 2) v) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ g k : K₂, g ∈ rankTwoOpenLevel v m → ψ.val (g*k) = ψ.val k := by
  obtain ⟨m,hm,h⟩ := rankTwoLevels_cofinal v (leftStabilizer v ψ : Set K₂)
    (leftStabilizer_isOpen v ψ) (fun g hg k => ψ.property.2 ⟨g.val,hg⟩ g.property k)
  exact ⟨m,hm,fun g k hg => h hg k⟩

theorem integralBorel_mem_rankTwoLevel (m : ℕ) (b : B₂) (hb : b.val ∈ K₂) :
    (⟨b.val,hb⟩ : K₂) ∈ rankTwoOpenLevel v m := by
  rw [mem_rankTwoOpenLevel]
  change ‖b.val.val 1 0‖ ≤ _
  have h : b.val.val 1 0 = 0 := b.property.1 (show (0 : Fin 2) < 1 by decide)
  rw [h,norm_zero]
  exact pow_nonneg (inv_nonneg.mpr v.step_pos.le) _

/-- Actual characteristic vector of the rank-two level in the compact picture. -/
def rankTwoLevelCompact (m : ℕ) : compactPictureSpace (n := 2) v := by
  let U := rankTwoOpenLevel v m
  let f := LocallyConstant.charFn ℂ U.isClopen
  refine ⟨f,⟨f.isLocallyConstant,?_⟩⟩
  intro b hb g
  have hi : (⟨b.val,hb⟩ : K₂) ∈ U := integralBorel_mem_rankTwoLevel v m b hb
  have hif : (⟨b.val,hb⟩ : K₂)*g ∈ U ↔ g ∈ U := by
    constructor
    · intro H
      have h := U.mul_mem (U.inv_mem hi) H
      simpa [← mul_assoc] using h
    · exact U.mul_mem hi
  classical
  simp only [f,LocallyConstant.coe_charFn,Set.indicator,Pi.one_apply]
  change (if (⟨b.val,hb⟩ : K₂)*g ∈ U then (1 : ℂ) else 0) =
    (if g ∈ U then (1 : ℂ) else 0)
  rw [hif]

@[simp] theorem rankTwoLevelCompact_apply (m : ℕ) (g : K₂) :
    (rankTwoLevelCompact v m).val g = if g ∈ rankTwoOpenLevel v m then 1 else 0 := by
  classical
  change LocallyConstant.charFn ℂ (rankTwoOpenLevel v m).isClopen g = _
  simp [LocallyConstant.coe_charFn,Set.indicator]

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
