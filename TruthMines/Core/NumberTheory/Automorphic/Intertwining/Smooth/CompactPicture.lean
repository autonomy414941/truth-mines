/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries

/-! # Compact realization of unramified induction -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix Filter Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith

open scoped Topology

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Bv" => upperBorel (F := Fv) n
local notation "Kv" => finitePlaceIntegralSubgroup n v

/-- Compact picture of normalized unramified induction: locally constant functions on
the hyperspecial compact subgroup, left invariant by its integral Borel. -/
def compactPictureSpace : Submodule ℂ (Kv → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (b : Bv) (hb : b.val ∈ Kv) (k : Kv), f (⟨b.val,hb⟩ * k) = f k}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp⟩
  add_mem' hf hg := ⟨hf.1.comp₂ hg.1 (· + ·), by
    intro b hb k
    simp only [Pi.add_apply,hf.2 b hb k,hg.2 b hb k]⟩
  smul_mem' a _f hf := ⟨hf.1.comp (a • ·), by
    intro b hb k
    simp only [Pi.smul_apply,hf.2 b hb k]⟩

variable (α : Fin n → ℂˣ)
local notation "χv" => normalizedUnramifiedCharacter v α

def compactRestrict : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] compactPictureSpace (n := n) v where
  toFun f := ⟨f.val.val ∘ Subtype.val, ⟨f.property.comp_continuous continuous_subtype_val,by
    intro b hb k
    change f.val.val (b.val * k.val) = f.val.val k.val
    have hleft := f.val.property b k.val
    change f.val.val (b.val*k.val) = (χv b : ℂ) * f.val.val k.val at hleft
    rw [hleft,normalizedUnramifiedCharacter_apply_integral v α b hb,Units.val_one,one_mul]⟩⟩
  map_add' f g := rfl
  map_smul' a f := rfl

def compactExtendFn (ψ : compactPictureSpace (n := n) v) (g : Gv) : ℂ :=
  let p := borelIntegralFactor v g
  (χv p.1.1 : ℂ) * ψ.val p.1.2

private theorem compactExtendFn_apply (ψ : compactPictureSpace (n := n) v)
    {g : Gv} {b : Bv} {k : Kv} (h : g = b.val*k.val) :
    compactExtendFn v α ψ g = (χv b : ℂ) * ψ.val k := by
  let p := borelIntegralFactor v g
  let h₀ := p.property.symm.trans h
  let c := b⁻¹ * p.1.1
  have hc : c.val ∈ Kv := borelIntegralOverlap_mem v h₀
  have hK : (⟨c.val,hc⟩ : Kv) * p.1.2 = k := by
    apply Subtype.ext
    change c.val * p.1.2.val = k.val
    rw [show c.val = k.val*p.1.2.val⁻¹ from borelIntegralOverlap_val v h₀]
    simp
  have hψ : ψ.val p.1.2 = ψ.val k := (ψ.property.2 c hc p.1.2).symm.trans (congrArg ψ.val hK)
  change (χv p.1.1 : ℂ) * ψ.val p.1.2 = _
  rw [character_eq_of_bk_eq v α h₀,hψ]

theorem compactExtendFn_left (ψ : compactPictureSpace (n := n) v) (b : Bv) (g : Gv) :
    compactExtendFn v α ψ (b.val*g) = (χv b : ℂ) * compactExtendFn v α ψ g := by
  let p := borelIntegralFactor v g
  have h : b.val * g = (b * p.1.1).val * p.1.2.val := by
    exact (congrArg (fun z => b.val * z) p.property).trans (mul_assoc _ _ _).symm
  rw [compactExtendFn_apply v α ψ h,compactExtendFn_apply v α ψ p.property,
    map_mul,Units.val_mul,mul_assoc]

theorem compactExtendFn_locallyConstant (ψ : compactPictureSpace (n := n) v) :
    IsLocallyConstant (compactExtendFn v α ψ) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro g
  let p := borelIntegralFactor v g
  obtain ⟨U,hU,hm,he⟩ := (IsLocallyConstant.iff_exists_open ψ.val).1 ψ.property.1 p.1.2
  obtain ⟨O,hO,hOU⟩ := isOpen_induced_iff.mp hU
  have hOU' : ∀ (k : Kv), k ∈ U ↔ k.val ∈ O := fun k => by rw [← hOU]; rfl
  let V := (fun h : Gv => p.1.1.val⁻¹*h) ⁻¹' (O ∩ (Kv : Set Gv))
  refine ⟨V,(hO.inter (finitePlaceIntegralSubgroup_isOpen n v)).preimage
    (continuous_const.mul continuous_id),?_,?_⟩
  · change p.1.1.val⁻¹ * g ∈ O ∩ (Kv : Set Gv)
    have h₀ : p.1.1.val⁻¹ * g = p.1.2.val := calc
      _ = p.1.1.val⁻¹ * (p.1.1.val*p.1.2.val) :=
        congrArg (fun z => p.1.1.val⁻¹*z) p.property
      _ = _ := by simp
    rw [h₀]
    exact ⟨(hOU' p.1.2).1 hm,p.1.2.property⟩
  · intro g' hg'
    change p.1.1.val⁻¹*g' ∈ O ∩ (Kv : Set Gv) at hg'
    let k : Kv := ⟨p.1.1.val⁻¹*g',hg'.2⟩
    have hg'bk : g' = p.1.1.val*k.val := by simp [k]
    rw [compactExtendFn_apply v α ψ hg'bk,compactExtendFn_apply v α ψ p.property]
    rw [he k ((hOU' k).2 hg'.1)]

def compactExtend (ψ : compactPictureSpace (n := n) v) : UnramifiedPrincipalSeriesSpace v α :=
  ⟨⟨compactExtendFn v α ψ,compactExtendFn_left v α ψ⟩,compactExtendFn_locallyConstant v α ψ⟩

/-- Iwasawa restriction is an equivalence on the genuine normalized principal series. -/
def compactPictureEquiv : UnramifiedPrincipalSeriesSpace v α ≃ₗ[ℂ] compactPictureSpace (n := n) v :=
  LinearEquiv.ofLinearMap (compactRestrict v α)
    { toFun := compactExtend v α
      map_add' p q := by
        apply Subtype.ext; apply Subtype.ext; funext g
        let z : ℂ := χv (borelIntegralFactor v g).1.1
        let k := (borelIntegralFactor v g).1.2
        change z * (p.val k + q.val k) = z*p.val k + z*q.val k
        exact mul_add ..
      map_smul' c p := by
        apply Subtype.ext; apply Subtype.ext; funext g
        change _ * (c * _) = c * (_ * _)
        ring }
    (by
      ext ψ k
      change compactExtendFn v α ψ k.val = ψ.val k
      rw [compactExtendFn_apply v α ψ (b := 1) (k := k) (by simp)]
      simp)
    (by
      ext f g
      let p := borelIntegralFactor v g
      have he : compactExtendFn v α (compactRestrict v α f) g = _ := compactExtendFn_apply v α _ p.property
      change compactExtendFn v α (compactRestrict v α f) g = f.val.val g
      rw [he]
      have hc := f.val.property p.1.1 p.1.2.val
      change f.val.val (p.1.1.val*p.1.2.val) = (χv p.1.1 : ℂ) * f.val.val p.1.2.val at hc
      exact hc.symm.trans (congrArg f.val.val p.property.symm))

/-- The extension is independent of the chosen Borel–compact factorization. -/
theorem compactExtend_at_bk (ψ : compactPictureSpace (n := n) v) (b : Bv) (k : Kv) :
    (compactExtend v α ψ).val.val (b.val*k.val) = (χv b : ℂ) * ψ.val k :=
  compactExtendFn_apply v α ψ rfl

@[simp] theorem compactExtend_at_compact (ψ : compactPictureSpace (n := n) v) (k : Kv) :
    (compactExtend v α ψ).val.val k.val = ψ.val k := by
  change compactExtendFn v α ψ k.val = ψ.val k
  rw [compactExtendFn_apply v α ψ (b := 1) (k := k) (by simp)]
  simp

@[simp] theorem compactPictureEquiv_symm_apply_compact (ψ : compactPictureSpace (n := n) v) (k : Kv) :
    ((compactPictureEquiv v α).symm ψ).val.val k.val = ψ.val k :=
  compactExtend_at_compact v α ψ k

@[simp] theorem compactPictureEquiv_apply (f : UnramifiedPrincipalSeriesSpace v α) (k : Kv) :
    (compactPictureEquiv v α f).val k = f.val.val k.val := rfl

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
