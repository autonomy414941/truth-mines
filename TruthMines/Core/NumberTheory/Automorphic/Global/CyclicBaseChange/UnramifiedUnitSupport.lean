/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedLattice
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.IntegralNormLift
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.GeneratorNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import Mathlib.GroupTheory.DoubleCoset

/-!
Integral polynomial norm roots, their actual centralizers, and the precise twisted unit-test support.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Matrix Set Function NumberField MulAction
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.IntegralDescent TruthMines.Core.NumberTheory.Automorphic.IntegralLattice TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedLattice
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.GeneratorNorm
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit

variable {A : Type*} [CommRing A] {n : ℕ}

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
variable (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
local notation "D" => MulAction.stabilizer Gal(L/K) (Place.fin w)
local notation "F" => v.place.Completion
local notation "E" => w.place.Completion
local notation "R" => integers F
local notation "W" => integers E
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "V" => Fin n → E
local notation "H" => integralSubgroup n (ValuationSubring.toSubring (integers E))
local notation "H₀" => integralSubgroup n (ValuationSubring.toSubring (integers F))

theorem actualIntegralNormRoot_any (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤) (u : GeneralLinearGroup (Fin n) R) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let Q := GeneralLinearGroup.map (algebraMap R W) u
    ∃ δ : GeneralLinearGroup (Fin n) W,
      twistedNorm (glCoefficients n (actualIntegerFrobHom hw s)) (orderOf s) δ = Q ∧
      (∃ c : Fin n → W, δ.val = coeffEval n Q.val c) ∧
      (∃ c : Fin n → W, δ.inv = coeffEval n Q.val c) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let α : D →* MulAut (GeneralLinearGroup (Fin n) W) :=
    (glCoefficients n).comp (actualIntegerFrobHom hw)
  let Q := GeneralLinearGroup.map (algebraMap R W) u
  obtain ⟨g,hg⟩ := FinPlace.exists_isArithFrobAt K w
  let s₀ : D := ⟨g,FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  have hs₀ : Subgroup.zpowers s₀=⊤ := arithmeticFrob_generator he hg
  have ho : orderOf s₀ = w.relF (algebraMap K L) := by
    rw [orderOf_eq_card_of_zpowers_eq_top hs₀,Place.card_stabilizer,FinPlace.relDeg_fin,he,one_mul]
  obtain ⟨δ,hδ,⟨c,hc⟩,⟨b,hb⟩⟩ := actualIntegralNormRoot n hw he hg u
  have hQ (d : D) : Q.val.map (actualIntegerFrobHom hw d).toRingHom = Q.val := by
    apply Matrix.ext
    intro i j
    exact (actualIntegerFrobHom hw d).commutes _
  have hpol (d : D) : (α d δ).val = coeffEval n Q.val (fun i => actualIntegerFrobHom hw d (c i)) := by
    change δ.val.map (actualIntegerFrobHom hw d).toRingHom = _
    rw [hc,map_coeffEval,hQ]
    rfl
  have hcomm (d e : D) : Commute (α d δ) (α e δ) := by
    apply Units.ext
    change (α d δ).val * (α e δ).val = (α e δ).val * (α d δ).val
    rw [hpol,hpol]
    exact (commute_coeffEval _ _ _).eq
  have hN := orderedNorm_eq_of_generators α δ hcomm s s₀ hs hs₀
  change twistedNorm (glCoefficients n (actualIntegerFrobHom hw s)) (orderOf s) δ =
    twistedNorm (glCoefficients n (actualIntegerFrobHom hw s₀)) (orderOf s₀) δ at hN
  rw [ho,hδ] at hN
  exact ⟨δ,hN,⟨c,hc⟩,⟨b,hb⟩⟩

/-- Unconditional actual integral polynomial norm root for every
generator of an unramified local Galois group. -/
theorem exists_integralPolynomialNormRoot (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤) (u : B) (hu : u ∈ H₀) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    let U := GeneralLinearGroup.map (algebraMap F E) u
    ∃ δ : G, cyclicNorm σ n δ = U ∧
      (∃ c : Fin n → W, δ.val = coeffEval n U.val (fun i => (c i : E))) ∧
      (∃ c : Fin n → W, δ.inv = coeffEval n U.val (fun i => (c i : E))) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  obtain ⟨u₀,rfl⟩ := hu
  let σ := Place.stabilizerEquiv hw s
  let ψ : GeneralLinearGroup (Fin n) W →* G := GeneralLinearGroup.map (algebraMap W E)
  obtain ⟨δ,hδ,⟨c,hc⟩,⟨b,hb⟩⟩ := actualIntegralNormRoot_any hw he s hs u₀
  let U₀ := GeneralLinearGroup.map (algebraMap R W) u₀
  have hQ : ψ U₀ = GeneralLinearGroup.map (algebraMap F E)
      (GeneralLinearGroup.map (integers F).toSubring.subtype u₀) := by
    apply Units.ext
    ext i j
    rfl
  have hψ (z : GeneralLinearGroup (Fin n) W) :
      ψ (glCoefficients n (actualIntegerFrobHom hw s) z) =
        glCoefficients n σ (ψ z) := by
    apply Units.ext
    ext i j
    rfl
  have hnorm := twistedNorm_map_intertwining ψ
    (glCoefficients n (actualIntegerFrobHom hw s)) (glCoefficients n σ) hψ (orderOf s) δ
  rw [hδ,hQ] at hnorm
  have horder : orderOf σ = orderOf s := (Place.stabilizerEquiv hw).orderOf_eq s
  refine ⟨ψ δ,?_,⟨c,?_⟩,⟨b,?_⟩⟩
  · rw [cyclicNorm]
    change twistedNorm (glCoefficients n σ) (orderOf σ) (ψ δ) = _
    rw [horder]
    exact hnorm.symm
  · change δ.val.map (algebraMap W E) = _
    rw [hc,map_coeffEval]
    exact congrArg (fun M => coeffEval n M (fun i => (c i:E))) (congrArg Units.val hQ)
  · change δ.inv.map (algebraMap W E) = _
    rw [hb,map_coeffEval]
    exact congrArg (fun M => coeffEval n M (fun i => (b i:E))) (congrArg Units.val hQ)

theorem coeffEval_preserves_lattice (U : G) (Λ : Submodule W V)
    (h : ∀ x∈Λ,U.val *ᵥ x ∈ Λ) (c : Fin n → W) (x : V) (hx : x∈Λ) :
    coeffEval n U.val (fun i => (c i:E)) *ᵥ x ∈ Λ := by
  have hp (k : ℕ) : U.val^k *ᵥ x ∈ Λ := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec]
      exact h _ ih
  rw [coeffEval,Matrix.sum_mulVec]
  apply Λ.sum_mem
  intro i _
  rw [Matrix.smul_mulVec]
  exact Λ.smul_mem (c i) (hp i.val)

theorem polynomialRoot_integral_conj (U δ g : G)
    (hδ : ∃ c : Fin n → W, δ.val = coeffEval n U.val (fun i => (c i:E)))
    (hδinv : ∃ c : Fin n → W, δ.inv = coeffEval n U.val (fun i => (c i:E)))
    (hU : g⁻¹ * U * g ∈ H) : g⁻¹ * δ * g ∈ H := by
  have hp := (matrixLattice_preserves_iff g U).mp hU
  obtain ⟨c,hc⟩ := hδ
  obtain ⟨b,hb⟩ := hδinv
  apply (matrixLattice_preserves_iff g δ).mpr
  constructor
  · intro x hx
    rw [hc]
    exact coeffEval_preserves_lattice U (matrixLattice g) hp.1 c x hx
  · intro x hx
    rw [hb]
    exact coeffEval_preserves_lattice U (matrixLattice g) hp.1 b x hx

/-- Exact geometric support for a polynomial norm root: the twisted
integral conjugators are precisely the norm-stable and Galois-stable
integral lattices. -/
theorem twisted_support_iff (s : D) (U δ g : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
          cyclicNorm (Place.stabilizerEquiv hw s) n δ=U)
    (hδ : ∃ c : Fin n → W, δ.val = coeffEval n U.val (fun i => (c i:E)))
    (hδinv : ∃ c : Fin n → W, δ.inv = coeffEval n U.val (fun i => (c i:E))) :
    g⁻¹*δ*localGLAction hw s g ∈ H ↔
      g⁻¹*U*g ∈ H ∧ g⁻¹*localGLAction hw s g ∈ H := by
  let := Place.mapAlgebra (algebraMap K L) hw
  have he : g⁻¹*δ*localGLAction hw s g =
      (g⁻¹*δ*g)*(g⁻¹*localGLAction hw s g) := by group
  constructor
  · intro h
    have hn := norm_support_integral hw s δ g h
    change g⁻¹ * cyclicNorm (Place.stabilizerEquiv hw s) n δ * g ∈ H at hn
    rw [hN] at hn
    have hδg := polynomialRoot_integral_conj U δ g hδ hδinv hn
    exact ⟨hn, (H).mul_mem_cancel_left hδg |>.mp (he ▸ h)⟩
  · rintro ⟨hU,hσ⟩
    rw [he]
    exact (H).mul_mem (polynomialRoot_integral_conj U δ g hδ hδinv hU) hσ

theorem fixedGL_descends (s : D) (hs : Subgroup.zpowers s=⊤)
    (g : G) (hg : localGLAction hw s g=g) :
    ∃ a : B, GeneralLinearGroup.map (Place.map (algebraMap K L) hw) a = g := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let ρ := Place.stabilizerEquiv hw s
  have hentry (z : E) (hz : ρ z=z) :
      z ∈ Set.range (Place.map (algebraMap K L) hw) := by
    apply (Place.mem_range_map hw z).mpr
    intro t
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hs.symm ▸ Subgroup.mem_top t)
    change Place.stabilizerEquiv hw (s^k) z = z
    rw [map_zpow]
    exact MulAction.mem_fixedBy_zpow (show z∈MulAction.fixedBy E ρ from hz) k
  have hginv : localGLAction hw s g⁻¹=g⁻¹ := by rw [localGLAction_inv,hg]
  apply (Gn.mem_range_map (Place.map (algebraMap K L) hw)
    (Place.map_isometry (algebraMap K L) hw).injective g).mpr
  constructor
  · intro i j
    apply hentry
    exact congrArg (fun x : G => x.val i j) hg
  · intro i j
    apply hentry
    exact congrArg (fun x : G => x.val i j) hginv

/-- Twisted stabilizer membership descends to the ordinary centralizer
whenever the norm root commutes with its norm centralizer. -/
private theorem normRoot_centralizer_of_commutes (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ g : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
       cyclicNorm (Place.stabilizerEquiv hw s) n δ =
        GeneralLinearGroup.map (algebraMap F E) u)
    (hcommδ : ∀ x : G, Commute x
      (GeneralLinearGroup.map (Place.map (algebraMap K L) hw) u) → Commute x δ) :
    g⁻¹ * δ * localGLAction hw s g = δ ↔
      ∃ a : B, GeneralLinearGroup.map (Place.map (algebraMap K L) hw) a = g ∧ Commute a u := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  let φ : B →* G := GeneralLinearGroup.map (algebraMap F E)
  let U := φ u
  have hN' : cyclicNorm σ n δ=U := hN
  have hinj : Function.Injective φ := by
    intro a b hab
    apply Units.ext
    exact Matrix.map_injective (algebraMap F E).injective (congrArg Units.val hab)
  constructor
  · intro ht
    have h := orderedNorm_twisted_conjugate (glCoefficients n σ) g δ (orderOf σ)
    rw [show g⁻¹ * δ * glCoefficients n σ g=δ from ht,
      ←map_pow,pow_orderOf_eq_one,map_one,MulAut.one_apply] at h
    change cyclicNorm σ n δ = g⁻¹ * cyclicNorm σ n δ * g at h
    rw [hN'] at h
    have hU : Commute g U := by
      change g*U=U*g
      calc
        g*U = g*(g⁻¹*U*g) := congrArg (g*·) h
        _ = _ := by group
    have hδ := hcommδ g hU
    have hδ' : g⁻¹*δ*g=δ := by
      rw [mul_assoc,←hδ.eq,←mul_assoc,inv_mul_cancel,one_mul]
    have hfix : localGLAction hw s g=g := mul_left_cancel (ht.trans hδ'.symm)
    obtain ⟨a,ha⟩ := fixedGL_descends hw s hs g hfix
    refine ⟨a,ha,?_⟩
    have ha' : φ a=g := ha
    apply hinj
    rw [map_mul,map_mul,ha']
    exact hU.eq
  · rintro ⟨a,ha,h⟩
    have hg : Commute g U := by
      change Commute g (φ u)
      rw [← ha]
      exact h.map φ
    have hf : localGLAction hw s g=g := by
      rw [←ha]
      exact baseGLAction_fixed hw s a
    rw [hf,mul_assoc,←(hcommδ g hg).eq,←mul_assoc,inv_mul_cancel,one_mul]

theorem twistedCentralizer_eq_baseMap_of_commutes (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
       cyclicNorm (Place.stabilizerEquiv hw s) n δ =
        GeneralLinearGroup.map (algebraMap F E) u)
    (hcommδ : ∀ x : G, Commute x
      (GeneralLinearGroup.map (Place.map (algebraMap K L) hw) u) → Commute x δ) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    twistedCentralizer (Place.stabilizerEquiv hw s) n δ =
      (Subgroup.centralizer ({u} : Set B)).map (GeneralLinearGroup.map (algebraMap F E)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  apply Subgroup.ext
  intro g
  rw [mem_twistedCentralizer_iff,Subgroup.mem_map]
  have ht : δ * localGLAction hw s g = g * δ ↔ g⁻¹ * δ * localGLAction hw s g = δ := by
    rw [mul_assoc]
    exact inv_mul_eq_iff_eq_mul.symm
  change (δ*localGLAction hw s g=g*δ) ↔ _
  rw [ht,normRoot_centralizer_of_commutes hw s hs u δ g hN hcommδ]
  constructor
  · rintro ⟨a,ha,hc⟩
    exact ⟨a,Subgroup.mem_centralizer_singleton_iff.mpr hc.eq,ha⟩
  · rintro ⟨a,ha,hc⟩
    exact ⟨a,hc,Subgroup.mem_centralizer_singleton_iff.mp ha⟩

/-- The stabilizer of an integral polynomial norm root is the actual
embedded centralizer of its ordinary norm. -/
theorem twistedCentralizer_eq_baseMap (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
       cyclicNorm (Place.stabilizerEquiv hw s) n δ =
        GeneralLinearGroup.map (algebraMap F E) u)
    (hpol : ∃ c : Fin n → W, δ.val = coeffEval n
      (GeneralLinearGroup.map (Place.map (algebraMap K L) hw) u).val (fun i => (c i:E))) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    twistedCentralizer (Place.stabilizerEquiv hw s) n δ =
      (Subgroup.centralizer ({u} : Set B)).map (GeneralLinearGroup.map (algebraMap F E)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  apply twistedCentralizer_eq_baseMap_of_commutes hw s hs u δ hN
  intro x hx
  obtain ⟨c,hc⟩ := hpol
  apply Units.ext
  change x.val * δ.val = δ.val * x.val
  rw [hc]
  exact (commute_coeffEval_right _ _ _ (congrArg Units.val hx.eq)).eq

theorem baseMap_support_iff (s : D) (u b : B) (δ : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
       cyclicNorm (Place.stabilizerEquiv hw s) n δ =
        GeneralLinearGroup.map (algebraMap F E) u)
    (hpol : ∃ c : Fin n → W, δ.val = coeffEval n
      (GeneralLinearGroup.map (Place.map (algebraMap K L) hw) u).val (fun i => (c i:E)))
    (hpolInv : ∃ c : Fin n → W, δ.inv = coeffEval n
      (GeneralLinearGroup.map (Place.map (algebraMap K L) hw) u).val (fun i => (c i:E))) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let φ : B →* G := GeneralLinearGroup.map (algebraMap F E)
    (φ b)⁻¹ * δ * localGLAction hw s (φ b) ∈ H ↔ b⁻¹*u*b ∈ H₀ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let φ : B →* G := GeneralLinearGroup.map (algebraMap F E)
  change (φ b)⁻¹*δ*localGLAction hw s (φ b)∈H ↔ b⁻¹*u*b∈H₀
  rw [twisted_support_iff hw s (φ u) δ (φ b) hN hpol hpolInv,
    show localGLAction hw s (φ b)=φ b from baseGLAction_fixed hw s b,
    inv_mul_cancel, iff_true_intro (H).one_mem, and_true,←map_inv,←map_mul,←map_mul]
  exact baseChange_integralSubgroup_iff _

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
variable {G : Type*} [Group G] {C H : Subgroup G}

/-- The twisted unit test is constant on actual double cosets. -/
theorem doubleCoset_support_iff (α : MulAut G) (δ a b : G)
    (hC : ∀ c∈C,c⁻¹*δ*α c=δ) (hH : ∀ k∈H,α k∈H)
    (h : DoubleCoset.mk C H a=DoubleCoset.mk C H b) :
    a⁻¹*δ*α a∈H ↔ b⁻¹*δ*α b∈H := by
  obtain ⟨c,hc,k,hk,he⟩ := DoubleCoset.eq.mp h
  have h' : b⁻¹*δ*α b = k⁻¹*(a⁻¹*δ*α a)*α k := by
    rw [he,map_mul,map_mul]
    calc
      _ = k⁻¹*a⁻¹*(c⁻¹*δ*α c)*α a*α k := by group
      _ = _ := by rw [hC c hc]; group
  rw [h',H.mul_mem_cancel_right (hH k hk),H.mul_mem_cancel_left (H.inv_mem hk)]

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
