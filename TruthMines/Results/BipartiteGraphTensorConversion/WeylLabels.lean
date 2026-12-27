module

public import TruthMines.Results.BipartiteGraphTensorConversion.Statement
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact prime-dimensional Weyl phases and the isotropic eigenlabel
submodule of a pure state. No characteristic-two phase convention is
assumed. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BipartiteGraphTensorConversion

open scoped BigOperators Classical
open LinearMap

variable {p : ℕ} [NeZero p] {P : Type} [Fintype P]

abbrev Phase (p : ℕ) (P : Type) := PhaseSpace (ZMod p) P
abbrev State (p : ℕ) (P : Type) := (P → ZMod p) → ℂ
abbrev xp (u : Phase p P) : P → ZMod p := fun i => (u i).1
abbrev zp (u : Phase p P) : P → ZMod p := fun i => (u i).2
abbrev chi (a : ZMod p) : ℂ := ZMod.stdAddChar a

@[simp] theorem chi_zero : chi (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _

theorem chi_add (a b : ZMod p) : chi (a+b) = chi a*chi b := AddChar.map_add_eq_mul _ _ _

theorem chi_ne_zero (a : ZMod p) : chi a ≠ 0 := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  exact Complex.exp_ne_zero _

theorem chi_injective : Function.Injective (chi : ZMod p → ℂ) := ZMod.injective_stdAddChar

theorem chi_sum {I : Type*} (s : Finset I) (g : I → ZMod p) :
    chi (∑ i ∈ s, g i) = ∏ i ∈ s, chi (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha,chi_add,ih]

def phaseDot (z x : P → ZMod p) : ZMod p := ∑ i, z i*x i

theorem phaseDot_add_left (a b c : P → ZMod p) :
    phaseDot (a+b) c = phaseDot a c + phaseDot b c := by
  simp [phaseDot,add_mul,Finset.sum_add_distrib]

theorem phaseDot_add_right (a b c : P → ZMod p) :
    phaseDot a (b+c) = phaseDot a b + phaseDot a c := by
  simp [phaseDot,mul_add,Finset.sum_add_distrib]

theorem phaseDot_sub_right (a b c : P → ZMod p) :
    phaseDot a (b-c) = phaseDot a b - phaseDot a c := by
  simp [phaseDot,mul_sub,Finset.sum_sub_distrib]

@[simp] theorem phaseDot_zero_left (x : P → ZMod p) : phaseDot 0 x = 0 := by simp [phaseDot]
@[simp] theorem phaseDot_zero_right (z : P → ZMod p) : phaseDot z 0 = 0 := by simp [phaseDot]

theorem weyl_apply_char (u : Phase p P) (ψ : State p P) (y : P → ZMod p) :
    weylOp p u ψ y = chi (phaseDot (zp u) y)*ψ (y-xp u) := by
  change (∏ i, Complex.exp (2*Real.pi*Complex.I*(((u i).2*y i).val : ℂ)/(p:ℂ)))*_ = _
  rw [phaseDot,chi_sum]
  simp only [← ZMod.toCircle_apply,← ZMod.stdAddChar_apply]
  rfl

@[simp] theorem weyl_zero (ψ : State p P) : weylOp p (0 : Phase p P) ψ = ψ := by
  funext y
  rw [weyl_apply_char]
  change chi (phaseDot 0 y)*ψ (y-0) = _
  simp

theorem weyl_mul (u v : Phase p P) (ψ : State p P) :
    weylOp p u (weylOp p v ψ) = chi (-phaseDot (zp v) (xp u)) • weylOp p (u+v) ψ := by
  funext y
  rw [weyl_apply_char,weyl_apply_char,Pi.smul_apply,weyl_apply_char,smul_eq_mul]
  change chi (phaseDot (zp u) y)*(chi (phaseDot (zp v) (y-xp u))*ψ (y-xp u-xp v)) =
    chi (-phaseDot (zp v) (xp u))*(chi (phaseDot (zp u+zp v) y)*ψ (y-(xp u+xp v)))
  rw [phaseDot_sub_right,phaseDot_add_left,sub_sub]
  simp only [← mul_assoc,← chi_add]
  congr 2 <;> ring

def symplecticValue (u v : Phase p P) : ZMod p := phaseDot (zp v) (xp u)-phaseDot (zp u) (xp v)

theorem weyl_commute (u v : Phase p P) (ψ : State p P) :
    weylOp p u (weylOp p v ψ) = chi (-symplecticValue u v) • weylOp p v (weylOp p u ψ) := by
  rw [weyl_mul,weyl_mul,smul_smul,← chi_add,add_comm v u]
  congr 2
  dsimp [symplecticValue]
  ring

theorem weyl_label_scalar_unique (u v : Phase p P) {α : ℂ}
    (h : ∀ ψ : State p P, weylOp p u ψ = α • weylOp p v ψ) : u = v := by
  classical
  have hx : xp u = xp v := by
    by_contra hn
    have hh := congrFun (h (fun y => if y=0 then 1 else 0)) (xp u)
    rw [weyl_apply_char,Pi.smul_apply,smul_eq_mul,weyl_apply_char] at hh
    have hn' : xp u-xp v ≠ 0 := sub_ne_zero.mpr hn
    simp [hn'] at hh
    exact chi_ne_zero _ hh
  have ha : α=1 := by
    have hh := congrFun (h (fun _ => 1)) (0 : P → ZMod p)
    simp [weyl_apply_char,smul_eq_mul] at hh
    exact hh.symm
  have hz (i : P) : (u i).2 = (v i).2 := by
    let y : P → ZMod p := fun j => if j=i then 1 else 0
    have hh := congrFun (h (fun _ => 1)) y
    simp only [weyl_apply_char,mul_one,Pi.smul_apply,smul_eq_mul,ha,one_mul] at hh
    have hd := chi_injective hh
    simpa [phaseDot,y,zp] using hd
  funext i
  exact Prod.ext (congrFun hx i) (hz i)

theorem weyl_injective (u : Phase p P) : Function.Injective (weylOp p u) := by
  intro ψ φ h
  have hh := congrArg (weylOp p (-u)) h
  rw [weyl_mul,weyl_mul,neg_add_cancel,weyl_zero,weyl_zero] at hh
  exact smul_right_injective (State p P) (chi_ne_zero _) hh

/-- The actual alternating commutator pairing on prime-field labels. -/
def symplectic : BilinForm (ZMod p) (Phase p P) :=
  LinearMap.mk₂ (ZMod p) symplecticValue
    (by
      intro a b c
      change phaseDot (zp c) (xp a+xp b)-phaseDot (zp a+zp b) (xp c) = _
      rw [phaseDot_add_right,phaseDot_add_left]
      dsimp [symplecticValue]; ring)
    (by
      intro a u v
      simp only [symplecticValue,phaseDot,xp,zp,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
      congr 1 <;> simp_rw [← Finset.sum_mul] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring)
    (by
      intro a b c
      change phaseDot (zp b+zp c) (xp a)-phaseDot (zp a) (xp b+xp c) = _
      rw [phaseDot_add_left,phaseDot_add_right]
      dsimp [symplecticValue]; ring)
    (by
      intro a u v
      simp only [symplecticValue,phaseDot,xp,zp,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
      congr 1 <;> simp_rw [← Finset.sum_mul] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring)

@[simp] theorem symplectic_apply (u v : Phase p P) : symplectic u v = symplecticValue u v := rfl

theorem symplectic_skew (u v : Phase p P) : symplectic v u = -symplectic u v := by
  simp [symplecticValue]
  ring

theorem symplectic_refl : (symplectic (p:=p) (P:=P)).IsRefl := by
  intro u v h
  rw [symplectic_skew u v,h,neg_zero]

theorem symplectic_nondegenerate : (symplectic (p:=p) (P:=P)).Nondegenerate := by
  classical
  have hl : (symplectic (p:=p) (P:=P)).SeparatingLeft := by
    intro u h
    funext i
    have a := h (Pi.single i (0,1))
    have b := h (Pi.single i (1,0))
    have hx : (u i).1=0 := by
      simpa [symplecticValue,phaseDot,xp,zp,Pi.single_apply,ite_mul,mul_ite] using a
    have hz : (u i).2=0 := by
      simpa [symplecticValue,phaseDot,xp,zp,Pi.single_apply,ite_mul,mul_ite] using b
    exact Prod.ext hx hz
  refine ⟨hl,fun u h => hl u (fun v => ?_)⟩
  rw [symplectic_skew v u,h,neg_zero]

section Eigenlabels

variable [Fact p.Prime]

def eigenlabelsAdd (ψ : State p P) : AddSubgroup (Phase p P) where
  carrier := {u | ∃ α : ℂ, α ≠ 0 ∧ weylOp p u ψ = α • ψ}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro u v ⟨α,hα,hu⟩ ⟨β,hβ,hv⟩
    let c := chi (-phaseDot (zp v) (xp u))
    have hc : c ≠ 0 := chi_ne_zero _
    have h := weyl_mul u v ψ
    rw [hv,map_smul,hu,smul_smul] at h
    refine ⟨β*α/c,div_ne_zero (mul_ne_zero hβ hα) hc,?_⟩
    calc
      weylOp p (u+v) ψ = c⁻¹ • (c • weylOp p (u+v) ψ) := by simp [smul_smul,hc]
      _ = _ := by rw [← h,smul_smul]; congr 1; field_simp
  neg_mem' := by
    rintro u ⟨α,hα,hu⟩
    let c := chi (-phaseDot (zp u) (xp (-u)))
    have hc : c ≠ 0 := chi_ne_zero _
    have h := weyl_mul (-u) u ψ
    rw [hu,map_smul,neg_add_cancel,weyl_zero] at h
    refine ⟨c/α,div_ne_zero hc hα,?_⟩
    calc
      weylOp p (-u) ψ = α⁻¹ • (α • weylOp p (-u) ψ) := by simp [smul_smul,hα]
      _ = _ := by rw [h,smul_smul]; congr 1; field_simp

def eigenlabels (ψ : State p P) : Submodule (ZMod p) (Phase p P) :=
  AddSubgroup.toZModSubmodule p (eigenlabelsAdd ψ)

@[simp] theorem mem_eigenlabels (ψ : State p P) (u : Phase p P) :
    u ∈ eigenlabels ψ ↔ ∃ α : ℂ, α ≠ 0 ∧ weylOp p u ψ = α • ψ := Iff.rfl

theorem eigenlabels_isotropic {ψ : State p P} (hψ : ψ≠0) {u v : Phase p P}
    (hu : u∈eigenlabels ψ) (hv : v∈eigenlabels ψ) : symplecticValue u v=0 := by
  obtain ⟨α,hα,hU⟩ := hu
  obtain ⟨β,hβ,hV⟩ := hv
  have h := weyl_commute u v ψ
  rw [hV,map_smul,hU,smul_smul,hU,map_smul,hV,smul_smul,smul_smul] at h
  have hh : β*α = chi (-symplecticValue u v)*(α*β) := smul_left_injective ℂ hψ h
  have hχ : chi (-symplecticValue u v)=1 := by
    apply (mul_right_cancel₀ (mul_ne_zero hα hβ))
    rw [← hh,mul_comm β α,one_mul]
  have hz := chi_injective (hχ.trans chi_zero.symm)
  exact neg_eq_zero.mp hz

theorem finrank_phase : Module.finrank (ZMod p) (Phase p P) = 2*Fintype.card P := by
  simp [Phase,PhaseSpace,Module.finrank_pi_fintype,Module.finrank_prod,mul_comm]

def IsStabilizerState (ψ : State p P) : Prop :=
  ψ≠0 ∧ Module.finrank (ZMod p) (eigenlabels ψ) = Fintype.card P

theorem eigenlabels_le_orthogonal {ψ : State p P} (hψ : ψ≠0) :
    eigenlabels ψ ≤ symplectic.orthogonal (eigenlabels ψ) := by
  intro u hu v hv
  exact eigenlabels_isotropic hψ hv hu

theorem eigenlabels_finrank_le {ψ : State p P} (hψ : ψ≠0) :
    Module.finrank (ZMod p) (eigenlabels ψ) ≤ Fintype.card P := by
  have h := Submodule.finrank_mono (eigenlabels_le_orthogonal hψ)
  rw [LinearMap.BilinForm.finrank_orthogonal symplectic_nondegenerate,finrank_phase] at h
  omega

theorem stabilizer_eq_orthogonal {ψ : State p P} (hψ : IsStabilizerState ψ) :
    symplectic.orthogonal (eigenlabels ψ) = eigenlabels ψ := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (eigenlabels_le_orthogonal hψ.1)
  rw [LinearMap.BilinForm.finrank_orthogonal symplectic_nondegenerate,finrank_phase,hψ.2]
  omega

end Eigenlabels

end TruthMines.Results.BipartiteGraphTensorConversion
