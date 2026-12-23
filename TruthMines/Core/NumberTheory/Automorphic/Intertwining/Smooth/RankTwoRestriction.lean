/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RankTwoValues
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RankTwoCyclicity
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Words
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RankTwoLevels
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Invertibility from the genuine rank-two restriction -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining


variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G₂" => FinitePlaceGL 2 v
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "q" => v.asIdeal.absNorm
local notation "H₁" => rankTwoOpenLevel v 1
local notation "s₂" => Equiv.swap (0 : Fin 2) 1

private def compactFlagGenerator : rightLevel v H₁ := by
  refine ⟨rankTwoLevelCompact v 1,?_⟩
  intro k u hu
  have he : k*u ∈ H₁ ↔ k ∈ H₁ := by
    constructor
    · intro h
      simpa [mul_assoc] using (rankTwoOpenLevel v 1).mul_mem h ((rankTwoOpenLevel v 1).inv_mem hu)
    · exact fun h => (rankTwoOpenLevel v 1).mul_mem h hu
  rw [rankTwoLevelCompact_apply,rankTwoLevelCompact_apply,he]

/-- The normalized straight rank-one inverse is valid on all smooth vectors in
GL₂: the genuine operators agree on the proven cyclic Iwahori vector. -/
theorem rankTwoRoot_inverse (α : Fin 2 → ℂˣ) (hα : GenericParameter v α) :
    let z := (α 0 : ℂ)/α 1
    (rootCompactLinear v rankTwoSimple z⁻¹).comp (rootCompactLinear v rankTwoSimple z) = LinearMap.id := by
  dsimp
  let z : ℂ := (α 0 : ℂ)/α 1
  let β := weylTwist s₂ α
  let H' := rootCompactLinear v rankTwoSimple z
  let H'' := rootCompactLinear v rankTwoSimple z⁻¹
  let C := H''.comp H'
  let E := compactPictureEquiv v α
  let T := E.symm.toLinearMap.comp (C.comp E.toLinearMap)
  have hβ := genericParameter_weylTwist v hα s₂
  have hβz : (β 0 : ℂ)/β 1 = z⁻¹ := by
    simp [β,z,weylTwist,Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right,inv_div]
  have hββ : weylTwist s₂ β = α := by
    funext i
    simp [β,weylTwist,Equiv.symm_swap,Equiv.swap_apply_self]
  have hC (g : G₂) (φ : compactPictureSpace (n := 2) v) :
      C (compactTranslation v α g φ) = compactTranslation v α g (C φ) := by
    change H'' (H' (compactTranslation v α g φ)) = compactTranslation v α g (H'' (H' φ))
    have hstep := rootCompactLinear_translation v rankTwoSimple α (hα 0 1 (by decide)) g φ
    change H' (compactTranslation v α g φ) = compactTranslation v β g (H' φ) at hstep
    rw [hstep]
    have hstep' := rootCompactLinear_translation v rankTwoSimple β (hβ 0 1 (by decide)) g (H' φ)
    rw [hβz,hββ] at hstep'
    exact hstep'
  have hT (g : G₂) (f : UnramifiedPrincipalSeriesSpace v α) :
      T (unramifiedPrincipalSeries v α g f) = unramifiedPrincipalSeries v α g (T f) := by
    have h := congrArg E.symm (hC g (E f))
    simpa [T,E,compactTranslation,LinearMap.comp_apply] using h
  have hz : z ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have h₁ : z ≠ (q : ℂ) := hα 0 1 (by decide)
  have h₂ : z ≠ (q : ℂ)⁻¹ := by
    intro h
    have hi : (α 1 : ℂ)/α 0 = z⁻¹ := by rw [show z = ((α 0 : ℂ)/α 1) by rfl,inv_div]
    exact hα 1 0 (by decide) (by rw [hi,h,inv_inv])
  let ψ := compactFlagGenerator v
  have hψ : C ψ.val = ψ.val := by
    obtain ⟨L,hL⟩ := existsStableCompactLevel v rankTwoSimple H₁
    have he (f : rightLevel v H₁) (r : ℂ) :
        rootCompactLinear v rankTwoSimple r f.val =
          (normalizedRootAtLevel v rankTwoSimple H₁ L hL f r).val :=
      rootCompactFn_from_level v rankTwoSimple r H₁ L hL f
    change rootCompactLinear v rankTwoSimple z⁻¹ (rootCompactLinear v rankTwoSimple z ψ.val) = ψ.val
    rw [he ψ z,he _ z⁻¹]
    exact congrArg Subtype.val (normalizedRoot_inverse_firstLevel v L hL ψ z hz h₁ h₂)
  have hF : T (flagGenerator v α) = flagGenerator v α := by
    change E.symm (C (E (E.symm ψ.val))) = E.symm ψ.val
    rw [E.apply_symm_apply,hψ]
  have hT_id : T = LinearMap.id := by
    apply LinearMap.ext_on (rankTwoFlag_is_cyclic v α)
    rintro _ ⟨g,rfl⟩
    rw [hT,hF]
    rfl
  change C = LinearMap.id
  apply LinearMap.ext
  intro f
  have hf := congrArg E (DFunLike.congr_fun hT_id (E.symm f))
  simpa [T,LinearMap.comp_apply] using hf

end

section

open Matrix Metric Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear

open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {i j : Fin n}
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G₂" => FinitePlaceGL 2 v
local notation "Gₙ" => FinitePlaceGL n v
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "Kₙ" => finitePlaceIntegralSubgroup n v
local notation "O" => Place.subring (Place.fin v)

abbrev Complement (i j : Fin n) := { a : Fin n // ¬ (a=i ∨ a=j) }

def pairLeft (hij : i ≠ j) : Fin 2 ≃ {a : Fin n // a=i ∨ a=j} := by
  let f (a : Fin 2) : {a : Fin n // a=i ∨ a=j} :=
    if a = 0 then ⟨i,Or.inl rfl⟩ else ⟨j,Or.inr rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    · have he : i = j := by simpa [f] using congrArg Subtype.val hab
      exact (hij he).elim
    · have he : j = i := by simpa [f] using congrArg Subtype.val hab
      exact (hij he.symm).elim
  · rintro ⟨a,rfl|rfl⟩
    · exact ⟨0,by simp [f]⟩
    · exact ⟨1,by simp [f]⟩

def pairEquiv (hij : i ≠ j) : Fin 2 ⊕ Complement i j ≃ Fin n :=
  (Equiv.sumCongr (pairLeft hij) (Equiv.refl _)).trans (Equiv.sumCompl (fun a => a=i ∨ a=j))

@[simp] private theorem pairEquiv_inl_zero (hij : i ≠ j) :
    pairEquiv hij (Sum.inl (0 : Fin 2)) = i := by
  change (if (0 : Fin 2) = 0 then i else j) = i
  simp

@[simp] private theorem pairEquiv_inl_one (hij : i ≠ j) :
    pairEquiv hij (Sum.inl (1 : Fin 2)) = j := by
  change (if (1 : Fin 2) = 0 then i else j) = j
  simp

@[simp] private theorem pairEquiv_inr (hij : i ≠ j) (a : Complement i j) :
    pairEquiv hij (Sum.inr a) = a.val := by simp [pairEquiv]

def blockPut (hij : i ≠ j) : Matrix (Fin 2) (Fin 2) Fv →* Matrix (Fin n) (Fin n) Fv :=
  (Matrix.reindexRingEquiv Fv (pairEquiv hij)).toMonoidHom.comp
    { toFun := fun A => Matrix.fromBlocks A 0 0 (1 : Matrix (Complement i j) (Complement i j) Fv)
      map_one' := Matrix.fromBlocks_one
      map_mul' A B := by rw [Matrix.fromBlocks_multiply]; simp }

private theorem blockPut_entry (hij : i ≠ j) (A : Matrix (Fin 2) (Fin 2) Fv)
    (a b : Fin 2 ⊕ Complement i j) :
    blockPut v hij A (pairEquiv hij a) (pairEquiv hij b) = Matrix.fromBlocks A 0 0 1 a b := by
  simp [blockPut,Matrix.reindexRingEquiv,Matrix.reindex]

/-- Embed an actual rank-two block in the selected two coordinates and put
the identity on the complement. -/
def embedRankTwo (hij : i ≠ j) : G₂ →* Gₙ := Units.map (blockPut v hij)

theorem embedRankTwo_swap (hij : i ≠ j) :
    embedRankTwo v hij (Gn.perm Fv (Equiv.swap (0 : Fin 2) 1)) =
      Gn.perm Fv (Equiv.swap i j) := by
  let e := pairEquiv hij
  have hswap (b : Fin 2 ⊕ Complement i j) :
      Equiv.swap i j (e b) = e (Sum.map (Equiv.swap (0 : Fin 2) 1) id b) := by
    rcases b with b|b
    · fin_cases b
      · change Equiv.swap i j (pairEquiv hij (Sum.inl (0 : Fin 2))) =
          pairEquiv hij (Sum.inl (Equiv.swap (0 : Fin 2) 1 0))
        simp
      · change Equiv.swap i j (pairEquiv hij (Sum.inl (1 : Fin 2))) =
          pairEquiv hij (Sum.inl (Equiv.swap (0 : Fin 2) 1 1))
        simp
    · change Equiv.swap i j (pairEquiv hij (Sum.inr b)) = pairEquiv hij (Sum.inr b)
      simpa only [pairEquiv_inr] using
        Equiv.swap_apply_of_ne_of_ne (fun h => b.property (Or.inl h))
          (fun h => b.property (Or.inr h))
  apply Units.ext
  ext a b
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  change blockPut v hij (Gn.perm Fv (Equiv.swap (0 : Fin 2) 1)).val (e a) (e b) =
    (Gn.perm Fv (Equiv.swap i j)).val (e a) (e b)
  rw [blockPut_entry, Gn.perm_apply, hswap]
  simp only [e.injective.eq_iff]
  rcases a with a|a <;> rcases b with b|b
  · change (Gn.perm Fv (Equiv.swap (0 : Fin 2) 1)).val a b =
      (if Sum.inl a = Sum.inl (Equiv.swap (0 : Fin 2) 1 b) then 1 else 0)
    simp [Gn.perm_apply]
  · simp
  · simp
  · change (1 : Matrix (Complement i j) (Complement i j) Fv) a b =
      (if Sum.inr a = Sum.inr b then 1 else 0)
    simp [Matrix.one_apply]

private theorem embedRankTwo_transvection
    (hij : i ≠ j) (a₀ b₀ : Fin 2) (ha : a₀ ≠ b₀) (x : Fv) :
    embedRankTwo v hij (GeneralLinearGroup.transvection a₀ b₀ ha x) =
      GeneralLinearGroup.transvection (pairEquiv hij (Sum.inl a₀))
        (pairEquiv hij (Sum.inl b₀))
        (fun h => ha (Sum.inl.inj ((pairEquiv hij).injective h))) x := by
  let e := pairEquiv hij
  apply Units.ext
  ext a b
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  change blockPut v hij (Matrix.transvection a₀ b₀ x) (e a) (e b) =
    Matrix.transvection (e (Sum.inl a₀)) (e (Sum.inl b₀)) x (e a) (e b)
  rw [blockPut_entry]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    e.injective.eq_iff]
  rcases a with a|a <;> rcases b with b|b
  · change Matrix.transvection a₀ b₀ x a b = _
    simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
  · change (0 : Fv) = _
    simp
  · change (0 : Fv) = _
    simp
  · change (1 : Matrix (Complement i j) (Complement i j) Fv) a b = _
    simp [Matrix.one_apply]

theorem embedRankTwo_upperTransvection (hij : i < j) (x : Fv) :
    embedRankTwo v hij.ne (upperTransvection rankTwoSimple.lt x).val =
      (upperTransvection hij x).val := by
  change embedRankTwo v hij.ne (GeneralLinearGroup.transvection 0 1 rankTwoSimple.lt.ne x) =
    GeneralLinearGroup.transvection i j hij.ne x
  simpa only [pairEquiv_inl_zero, pairEquiv_inl_one] using
    embedRankTwo_transvection v hij.ne 0 1 rankTwoSimple.lt.ne x

theorem embedRankTwo_lowerTransvection (hij : i < j) (x : Fv) :
    embedRankTwo v hij.ne (GeneralLinearGroup.transvection 1 0 rankTwoSimple.lt.ne' x) =
      GeneralLinearGroup.transvection j i hij.ne' x := by
  simpa only [pairEquiv_inl_zero, pairEquiv_inl_one] using
    embedRankTwo_transvection v hij.ne 1 0 rankTwoSimple.lt.ne' x

private theorem blockPut_integral (hij : i ≠ j) (A : Matrix (Fin 2) (Fin 2) Fv)
    (hA : ∀ a b, A a b ∈ O) (a b : Fin n) : blockPut v hij A a b ∈ O := by
  obtain ⟨a,rfl⟩ := (pairEquiv hij).surjective a
  obtain ⟨b,rfl⟩ := (pairEquiv hij).surjective b
  rw [blockPut_entry]
  rcases a with a|a <;> rcases b with b|b
  · exact hA a b
  · exact (Place.fin v).subring.zero_mem
  · exact (Place.fin v).subring.zero_mem
  · change (1 : Matrix (Complement i j) (Complement i j) Fv) a b ∈ O
    rw [Matrix.one_apply]
    split <;> simp

theorem embedRankTwo_integral (hij : i ≠ j) (g : K₂) : embedRankTwo v hij g.val ∈ Kₙ := by
  change embedRankTwo v hij g.val ∈ integralSubgroup n O
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff]
  have hg : g.val ∈ integralSubgroup 2 O := g.property
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff] at hg
  constructor
  · exact blockPut_integral v hij g.val.val hg.1
  · rw [← map_inv]
    exact blockPut_integral v hij (g.val⁻¹).val hg.2

def embedRankTwoCompact (hij : i ≠ j) : K₂ →* Kₙ where
  toFun g := ⟨embedRankTwo v hij g.val,embedRankTwo_integral v hij g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g g' := Subtype.ext (map_mul _ g.val g'.val)

private theorem blockPut_upper (hij : i < j) (A : Matrix (Fin 2) (Fin 2) Fv)
    (hA : ∀ a b, b < a → A a b = 0) (a b : Fin n) (hab : b < a) :
    blockPut v hij.ne A a b = 0 := by
  obtain ⟨a,rfl⟩ := (pairEquiv hij.ne).surjective a
  obtain ⟨b,rfl⟩ := (pairEquiv hij.ne).surjective b
  rw [blockPut_entry]
  rcases a with a|a <;> rcases b with b|b
  · change A a b = 0
    fin_cases a <;> fin_cases b
    · exact (lt_irrefl _ hab).elim
    · change pairEquiv hij.ne (Sum.inl (1 : Fin 2)) < pairEquiv hij.ne (Sum.inl (0 : Fin 2)) at hab
      rw [pairEquiv_inl_one,pairEquiv_inl_zero] at hab
      exact (hij.not_gt hab).elim
    · exact hA _ _ (by decide)
    · exact (lt_irrefl _ hab).elim
  · rfl
  · rfl
  · apply Matrix.one_apply_ne
    intro h
    exact lt_irrefl _ (h ▸ hab)

theorem embedRankTwo_upper (hij : i < j) (g : G₂)
    (hg : g ∈ upperBorel (F := Fv) 2) : embedRankTwo v hij.ne g ∈ upperBorel (F := Fv) n := by
  constructor
  · intro a b h
    exact blockPut_upper v hij g.val (fun a b h => hg.1 h) a b h
  · intro a b h
    rw [← map_inv]
    exact blockPut_upper v hij (g⁻¹).val (fun a b h => hg.2 h) a b h

private theorem blockPut_continuous (hij : i ≠ j) : Continuous (blockPut v hij) := by
  apply continuous_matrix
  intro a b
  obtain ⟨a,rfl⟩ := (pairEquiv hij).surjective a
  obtain ⟨b,rfl⟩ := (pairEquiv hij).surjective b
  simp_rw [blockPut_entry v hij]
  rcases a with a|a <;> rcases b with b|b
  · change Continuous (fun A : Matrix (Fin 2) (Fin 2) Fv => A a b)
    exact (continuous_apply b).comp (continuous_apply a)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

theorem embedRankTwo_continuous (hij : i ≠ j) : Continuous (embedRankTwo v hij) := by
  refine Units.continuous_iff.mpr ⟨?_,?_⟩
  · exact (blockPut_continuous v hij).comp Units.continuous_val
  · simp_rw [← map_inv]
    exact ((blockPut_continuous v hij).comp Units.continuous_val).comp continuous_inv

theorem embedRankTwoCompact_continuous (hij : i ≠ j) : Continuous (embedRankTwoCompact v hij) :=
  ((embedRankTwo_continuous v hij).comp continuous_subtype_val).subtype_mk _

/-- A section over the larger hyperspecial group restricts to a true rank-two
compact section on each right translate of the embedded subgroup. -/
def restrictCompactRankTwo (hij : i < j) (ψ : compactPictureSpace (n := n) v)
    (g : Kₙ) : compactPictureSpace (n := 2) v := by
  let f := fun k : K₂ => ψ.val (embedRankTwoCompact v hij.ne k*g)
  refine ⟨f,⟨ψ.property.1.comp_continuous ((embedRankTwoCompact_continuous v hij.ne).mul_const g),?_⟩⟩
  intro b hb k
  let b' : upperBorel (F := Fv) n := ⟨embedRankTwo v hij.ne b.val,embedRankTwo_upper v hij b.val b.property⟩
  have hB : b'.val ∈ Kₙ := embedRankTwo_integral v hij.ne ⟨b.val,hb⟩
  change ψ.val (embedRankTwoCompact v hij.ne ((⟨b.val,hb⟩ : K₂)*k)*g) = _
  rw [map_mul,mul_assoc]
  exact ψ.property.2 b' hB _

end

section

open Matrix MeasureTheory Filter
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear


variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {i j : Fin n}
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "Kₙ" => finitePlaceIntegralSubgroup n v
local notation "O" => Place.subring (Place.fin v)
local notation "q" => v.asIdeal.absNorm
local notation "s₂" => Equiv.swap (0 : Fin 2) 1

private theorem simpleKernel_restrict (h : IsSimpleRoot i j)
    (z : ℂ) (hz : z ≠ 0) (ψ : compactPictureSpace (n := n) v)
    (g : Kₙ) (k : K₂) (x : Fv) :
    fullSimpleKernel v (oneRootParameter (0 : Fin 2) z hz) rankTwoSimple
      (compactExtend v (oneRootParameter (0 : Fin 2) z hz) (restrictCompactRankTwo v h.lt ψ g))
      k.val x =
    fullSimpleKernel v (oneRootParameter i z hz) h
      (compactExtend v (oneRootParameter i z hz) ψ)
      (embedRankTwoCompact v h.lt.ne k * g).val x := by
  let α₂ := oneRootParameter (0 : Fin 2) z hz
  let α := oneRootParameter i z hz
  let ψ₂ := restrictCompactRankTwo v h.lt ψ g
  let emb := embedRankTwoCompact v h.lt.ne
  have he (u : K₂) : (emb u).val = embedRankTwo v h.lt.ne u.val := rfl
  by_cases hx : ‖x‖ ≤ 1
  · let y : O := ⟨x,Local.mem_integers.mpr hx⟩
    let σ := compactSwap v
    let ux := upperIntegral v y
    let σ' : Kₙ := ⟨Gn.perm Fv (Equiv.swap i j),
      perm_mem_finitePlaceIntegralSubgroup v (Equiv.swap i j)⟩
    let ux' : Kₙ := ⟨(upperTransvection h.lt x).val,
      transvection_mem_integralSubgroup O h.lt.ne y.property⟩
    have hσ : emb σ = σ' := Subtype.ext (embedRankTwo_swap v h.lt.ne)
    have hu : emb ux = ux' := Subtype.ext (embedRankTwo_upperTransvection v h.lt x)
    change (compactExtend v α₂ ψ₂).val.val (σ * ux * k).val =
      (compactExtend v α ψ).val.val (σ' * ux' * (emb k * g)).val
    rw [compactExtend_at_compact,compactExtend_at_compact]
    change ψ.val (emb (σ * ux * k) * g) = _
    rw [map_mul,map_mul,hσ,hu,mul_assoc,mul_assoc]
  · have hx' : 1 < ‖x‖ := lt_of_not_ge hx
    have hx₀ : x ≠ 0 := by
      intro hzero
      norm_num [hzero] at hx'
    let u : Fvˣ := Units.mk0 x hx₀
    let y : O := ⟨x⁻¹,Local.mem_integers.mpr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx'.le)⟩
    have hu : emb (lowerIntegral v rankTwoSimple y) = lowerIntegral v h y := by
      apply Subtype.ext
      exact embedRankTwo_lowerTransvection v h.lt y.val
    change (compactExtend v α₂ ψ₂).val.val
        (Gn.perm Fv s₂ * (upperTransvection rankTwoSimple.lt (u : Fv)).val * k.val) =
      (compactExtend v α ψ).val.val
        (Gn.perm Fv (Equiv.swap i j) * (upperTransvection h.lt (u : Fv)).val * (emb k*g).val)
    rw [fullSimpleKernel_nonintegral_factor v α₂ rankTwoSimple,
      fullSimpleKernel_nonintegral_factor v α h,
      oneRootParameter_ratio rankTwoSimple, oneRootParameter_ratio h]
    change _ * (compactExtend v α₂ ψ₂).val.val (lowerIntegral v rankTwoSimple y*k).val =
      _ * (compactExtend v α ψ).val.val (lowerIntegral v h y*(emb k*g)).val
    rw [compactExtend_at_compact,compactExtend_at_compact]
    change _ * ψ.val (emb (lowerIntegral v rankTwoSimple y*k)*g) = _
    simp only [map_mul,hu,mul_assoc]

/-- The continued root operator on a higher-rank compact section restricts to
the continued operator on the actual embedded rank-two compact group. -/
theorem rootCompactLinear_restrict (h : IsSimpleRoot i j) (z : ℂ)
    (ψ : compactPictureSpace (n := n) v) (g : Kₙ) :
    restrictCompactRankTwo v h.lt (rootCompactLinear v h z ψ) g =
      rootCompactLinear v rankTwoSimple z (restrictCompactRankTwo v h.lt ψ g) := by
  let ψ₂ := restrictCompactRankTwo v h.lt ψ g
  let U := compactStabilizer v ψ
  let U₂ := compactStabilizer v ψ₂
  let f := compactStabilizerElement v ψ
  let f₂ := compactStabilizerElement v ψ₂
  obtain ⟨L,hL⟩ := existsStableCompactLevel v h U
  obtain ⟨L₂,hL₂⟩ := existsStableCompactLevel v rankTwoSimple U₂
  apply Subtype.ext
  funext k
  let k' := embedRankTwoCompact v h.lt.ne k * g
  change (rootCompactLinear v h z f.val).val k' = (rootCompactLinear v rankTwoSimple z f₂.val).val k
  have hn := rootCompactFn_from_level v h z U L hL f
  change rootCompactLinear v h z f.val = _ at hn
  have h₂ := rootCompactFn_from_level v rankTwoSimple z U₂ L₂ hL₂ f₂
  change rootCompactLinear v rankTwoSimple z f₂.val = _ at h₂
  rw [hn,h₂]
  change rootNormalizedAt v h ψ k' L z = rootNormalizedAt v rankTwoSimple ψ₂ k L₂ z
  have he : rootNumerator v h ψ k' L = rootNumerator v rankTwoSimple ψ₂ k L₂ := by
    apply polyUnique_of_small_normalized v
    intro r hr₀ hr
    change rootNormalizedAt v h ψ k' L r = rootNormalizedAt v rankTwoSimple ψ₂ k L₂ r
    rw [rootNormalizedAt_oneRoot v h U L hL ψ f.property k' r hr₀ hr,
      rootNormalizedAt_oneRoot v rankTwoSimple U₂ L₂ hL₂ ψ₂ f₂.property k r hr₀ hr]
    apply congrArg (fun u : ℂ => u / gindikinKarpelevichFactor v r)
    exact integral_congr_ae (ae_of_all _ (fun x =>
      (simpleKernel_restrict v h r hr₀ ψ g k x).symm))
  rw [rootNormalizedAt,rootNormalizedAt,he]

/-- The exact simple root inverse in arbitrary rank and at every nonpole
parameter, including adjacent equal characters. -/
theorem simpleRootInverse (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (h : IsSimpleRoot i j) :
    (rootCompactLinear v h ((α j : ℂ)/α i)).comp (rootCompactLinear v h ((α i : ℂ)/α j)) =
      LinearMap.id := by
  let z : ℂ := (α i : ℂ) / α j
  have hz₀ : z ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hz : z ≠ (q : ℂ) := hα i j h.lt.ne
  have hinv : z⁻¹ ≠ (q : ℂ) := by
    rw [show z = (α i : ℂ)/α j from rfl,inv_div]
    exact hα j i h.lt.ne'
  let α₂ := oneRootParameter (0 : Fin 2) z hz₀
  have hα₂ : GenericParameter v α₂ := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · change (oneRootParameter (0 : Fin 2) z hz₀ 0 : ℂ) /
        oneRootParameter (0 : Fin 2) z hz₀ 1 ≠ (q : ℂ)
      rwa [oneRootParameter_ratio rankTwoSimple]
    · have he : (α₂ 1 : ℂ)/α₂ 0 = z⁻¹ := by
        rw [← inv_div,oneRootParameter_ratio rankTwoSimple]
      change (α₂ 1 : ℂ)/α₂ 0 ≠ (q : ℂ)
      rwa [he]
    · exact (hab rfl).elim
  have hR := rankTwoRoot_inverse v α₂ hα₂
  dsimp only at hR
  rw [oneRootParameter_ratio rankTwoSimple] at hR
  have hr : (α j : ℂ) / α i = z⁻¹ := (inv_div _ _).symm
  rw [hr]
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  funext g
  have he := DFunLike.congr_fun hR (restrictCompactRankTwo v h.lt ψ g)
  change rootCompactLinear v rankTwoSimple z⁻¹
      (rootCompactLinear v rankTwoSimple z (restrictCompactRankTwo v h.lt ψ g)) =
    restrictCompactRankTwo v h.lt ψ g at he
  rw [← rootCompactLinear_restrict v h,← rootCompactLinear_restrict v h] at he
  have h₁ := congrArg (fun f : compactPictureSpace (n := 2) v => f.val (1 : K₂)) he
  change (rootCompactLinear v h z⁻¹ (rootCompactLinear v h z ψ)).val
      (embedRankTwoCompact v h.lt.ne 1*g) =
    ψ.val (embedRankTwoCompact v h.lt.ne 1*g) at h₁
  simpa only [map_one,one_mul,LinearMap.comp_apply,LinearMap.id_apply] using h₁

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
