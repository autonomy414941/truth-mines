import CasselsUnramifiedModelScratch
import CasselsPlaceFinitePrimitiveScratch

open IntermediateField Filter
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsInertiaSpreadScratch CasselsUnramifiedModelScratch
open CasselsFiniteNativeGlueScratch CasselsUnitInflationScratch CasselsFiniteDescentScratch
open scoped Classical Topology

set_option autoImplicit false

noncomputable section
namespace CasselsUnramifiedZeroScratch

section ArgumentSubgroup

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G]

theorem exists_open_argument_subgroup (I : Subgroup G)
    (r : G → G → X) (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (hi : ∀ s t a b : G, a ∈ I → b ∈ I → r (s*a) (t*b) = r s t) :
    ∃ M : Subgroup G, IsOpen (M : Set G) ∧ I ≤ M ∧
      ∀ s t a b : G, a ∈ M → b ∈ M → r (s*a) (t*b) = r s t := by
  let f (x : Fin 2 → G) := r (x 0) (x 1)
  have hc : Continuous (fun z : Fin 2 → G => (z 0,z 1)) :=
    (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))
  have hf : IsLocallyConstant f := hr.comp_continuous hc
  obtain ⟨N,hN⟩ := FiniteCochainScratch.locallyConstant_tuple_uniform f hf
  have hNr (s t a b : G) (ha : a ∈ N) (hb : b ∈ N) :
      r (s*a) (t*b) = r s t := by
    have hpair (k : Fin 2) : ![a,b] k ∈ N := by
      fin_cases k <;> assumption
    simpa [f,Pi.mul_apply] using hN ![s,t] ![a,b] hpair
  let M : Subgroup G := N.toSubgroup ⊔ I
  have hM (s t a b : G) (ha : a ∈ M) (hb : b ∈ M) :
      r (s*a) (t*b) = r s t := by
    obtain ⟨c,hc,d,hd',rfl⟩ := Subgroup.mem_sup_of_normal_left.1 ha
    obtain ⟨u,hu,v,hv',rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hb
    rw [← mul_assoc,← mul_assoc,hi (s*c) (t*u) d v hd' hv']
    exact hNr s t c u hc hu
  have hMo : IsOpen (M : Set G) := Subgroup.isOpen_mono le_sup_left N.isOpen'
  exact ⟨M,hMo,le_sup_right,hM⟩

/-- Abstract descent across fibers, keeping both group instances explicit. -/
theorem factors_across_surjection_fibers {G₀ G₁ H Y : Type}
    [Group G₀] [Group G₁] [Group H]
    (q : G₀ →* H) (ψ : G₀ →* G₁) (M : Subgroup G₁)
    (r : G₁ → G₁ → Y)
    (hM : ∀ s t a b : G₁, a ∈ M → b ∈ M → r (s*a) (t*b) = r s t)
    (hker : ∀ s : G₀, q s = 1 → ψ s ∈ M)
    (s t s' t' : G₀) (hs : q s = q s') (ht : q t = q t') :
    r (ψ s) (ψ t) = r (ψ s') (ψ t') := by
  have ha : q (s⁻¹*s') = 1 := by rw [map_mul,map_inv,hs,inv_mul_cancel]
  have hb : q (t⁻¹*t') = 1 := by rw [map_mul,map_inv,ht,inv_mul_cancel]
  have he := hM (ψ s) (ψ t) (ψ (s⁻¹*s')) (ψ (t⁻¹*t'))
    (hker _ ha) (hker _ hb)
  rw [← map_mul,← map_mul,mul_inv_cancel_left,mul_inv_cancel_left] at he
  exact he.symm

end ArgumentSubgroup

variable (F : IntermediateField ℚ ℂ) [NumberField F]
variable {p : ℕ} [Fact p.Prime] {i : qbar →+* Qpbar p}

local notation "B" => Place.Completion (PPlace.place (pPlace F i))
local notation "A" => AlgebraicClosure B
local notation "G" => Field.absoluteGaloisGroup B

section ModelTools

variable {L : IntermediateField ℚ ℂ} [NumberField L]
variable (hFL : F ≤ L)

local notation "T" => Place.Completion (PPlace.place (pPlace L i))
local notation "H" => placeAbove F (i := i) hFL

theorem has_completion_unit (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (x : Aˣ) (hx : e x.val ∈ localField L i) (hxnorm : ‖e x.val‖ = 1) :
    letI := Place.mapAlgebra _ H
    ∃ y : (PPlace.place (pPlace L i)).subgroup,
      Units.map (closureCompletion F (i := i) e he hFL).toRingHom.toMonoidHom y.val = x := by
  let := Place.mapAlgebra _ H
  obtain ⟨z,hz⟩ := (closureCompletion_range F (i := i) e he hFL x.val).2 hx
  have hz0 : z ≠ 0 := fun h0 => x.ne_zero (by rw [← hz,h0,map_zero])
  let y : Tˣ := Units.mk0 z hz0
  have hy : y ∈ (PPlace.place (pPlace L i)).subgroup := by
    apply (Place.mem_subgroup _ y).2
    intro _
    change ‖z‖ = 1
    rw [← completionPadicEmbedding_norm L (i := i) z]
    have heq : completionPadicEmbedding L i z = e x.val := by
      rw [← hz]
      change completionPadicEmbedding L i z = e (e.symm (completionPadicEmbedding L i z))
      rw [e.apply_symm_apply]
    rw [heq]
    exact hxnorm
  exact ⟨⟨y,hy⟩,Units.ext hz⟩

theorem restriction_ker_le (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hLG : letI := incAlg hFL; IsGalois F L)
    (M : Subgroup G) (hMo : IsOpen (M : Set G))
    (hfield : ∀ x : IntermediateField.fixedField M, e x.val ∈ localField L i) :
    letI := incAlg hFL
    letI := hLG
    letI := Place.mapAlgebra _ H
    letI := Place.mapAlgebra_finite _ H
    letI := Place.mapAlgebra_isGalois H
    ∀ s : G, restrictClosure B T (closureCompletion F (i := i) e he hFL) s = 1 → s ∈ M := by
  let : Algebra F L := incAlg hFL
  let : IsGalois F L := hLG
  let := Place.mapAlgebra _ H
  let := Place.mapAlgebra_finite _ H
  let := Place.mapAlgebra_isGalois H
  let : IsGalois B A := ⟨⟩
  intro s hs
  let j := closureCompletion F (i := i) e he hFL
  change restrictClosure B T j s = 1 at hs
  let E := IntermediateField.fixedField M
  have hFix : E.fixingSubgroup = M :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨M,M.isClosed_of_isOpen hMo⟩
  rw [← hFix]
  apply (E.mem_fixingSubgroup_iff s).2
  intro x hx
  obtain ⟨z,hz⟩ := (closureCompletion_range F (i := i) e he hFL x).2 (hfield ⟨x,hx⟩)
  change closureAut B s x = x
  change j z = x at hz
  rw [← hz,← restrictClosure_commutes B T j s z,hs]
  rfl

end ModelTools

set_option maxHeartbeats 320000 in
private theorem primitive_of_unramified_cover
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hFL : F ≤ L) (hLG : letI := incAlg hFL; IsGalois F L)
    (hLu : localField L i ≤ unram p)
    (M : Subgroup G) (hMo : IsOpen (M : Set G))
    (hfield : ∀ x : IntermediateField.fixedField M, e x.val ∈ localField L i)
    (r : G → G → AbsoluteUnitTop B)
    (hM : ∀ s t a b : G, a ∈ M → b ∈ M → r (s*a) (t*b) = r s t)
    (hd : ∀ s t u : G, (AbsoluteUnitTop B).ρ s (r t u) -
      r (s*t) u + r s (t*u) - r s t = 0)
    (hval : ∀ s t : G, e ((show Additive Aˣ from r s t).toMul.val) ∈ localField L i)
    (hnorm : ∀ s t : G, ‖e ((show Additive Aˣ from r s t).toMul.val)‖ = 1) :
    ∃ a : G → AbsoluteUnitTop B, IsLocallyConstant a ∧
      ∀ s t : G, (AbsoluteUnitTop B).ρ s (a t) - a (s*t) + a s = r s t := by
  let : Algebra F L := incAlg hFL
  let : IsGalois F L := hLG
  let v := (pPlace F i).place
  let w := (pPlace L i).place
  let h : w.comap (algebraMap F L) = v := placeAbove F (i := i) hFL
  let T := w.Completion
  let := Place.mapAlgebra _ h
  let := Place.mapAlgebra_finite _ h
  let := Place.mapAlgebra_isGalois h
  let j : T →ₐ[B] A := closureCompletion F (i := i) e he hFL
  let q := restrictClosure B T j
  have hker (s : G) (hs : q s = 1) : s ∈ M :=
    restriction_ker_le F hFL e he hLG M hMo hfield s hs
  have hquot (s t s' t' : G) (hs : q s = q s') (ht : q t = q t') : r s t = r s' t' :=
    factors_across_surjection_fibers q (MonoidHom.id G) M r hM hker s t s' t' hs ht
  have hv' (s t : G) : ∃ x : w.subgroup,
      Additive.ofMul (Units.map j.toRingHom.toMonoidHom x.val) = r s t := by
    let a : Aˣ := (show Additive Aˣ from r s t).toMul
    obtain ⟨u,hu⟩ := has_completion_unit F hFL e he a
      (hval s t) (hnorm s t)
    exact ⟨u,congrArg Additive.ofMul hu⟩
  have hE := relE_eq_one_of_cover F (i := i) hFL hLu
  exact CasselsPlaceFinitePrimitiveScratch.primitive_of_finite_place_models
    (K := F) (L := L) (v := v) (w := w) (v₀ := finPlace F i) (w₀ := finPlace L i)
    rfl rfl h hE j r hd hv' hquot

set_option maxHeartbeats 320000 in
/-- A locally constant cochain invariant under inertia in both arguments and
valued in the unramified valuation units has zero genuine local Brauer class. -/
private theorem unramified_absolute_primitive
    (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hF : localField F i ≤ unram p)
    (r : G → G → AbsoluteUnitTop B)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (hd : ∀ s t u : G, (AbsoluteUnitTop B).ρ s (r t u) -
      r (s*t) u + r s (t*u) - r s t = 0)
    (hv : ∀ s t : G, let x := (show Additive Aˣ from r s t).toMul.val
      e x ∈ unram p ∧ ‖e x‖ = 1)
    (hi : ∀ s t a b : G, padicClosureAut F e he a ∈ inertia p →
      padicClosureAut F e he b ∈ inertia p → r (s*a) (t*b) = r s t) :
    ∃ u : G → AbsoluteUnitTop B, IsLocallyConstant u ∧
      ∀ s t : G, (AbsoluteUnitTop B).ρ s (u t) - u (s*t) + u s = r s t := by
  let : IsGalois B A := ⟨⟩
  let : CompactSpace G := inferInstanceAs (CompactSpace (A ≃ₐ[B] A))
  let : ZeroDimensionalSpace G := inferInstanceAs (ZeroDimensionalSpace (A ≃ₐ[B] A))
  let I := actualInertia F (i := i) e he
  obtain ⟨M,hMo,hMI,hM⟩ := exists_open_argument_subgroup I r hr hi
  let R (t : G × G) : A := (show Additive Aˣ from r t.1 t.2).toMul.val
  have hR : (Set.range R).Finite := by
    let : TopologicalSpace A := ⊥
    let : DiscreteTopology A := ⟨rfl⟩
    exact (isCompact_range (hr.comp (fun z : AbsoluteUnitTop B =>
      (show Additive Aˣ from z).toMul.val)).continuous).finite_of_discrete
  obtain ⟨L,hL,hFL,hLG,hLu,hfield,hval⟩ :=
    finite_model F (i := i) e he hF M hMo hMI (Set.range R) hR (by
      rintro x ⟨⟨s,t⟩,rfl⟩
      exact (hv s t).1)
  let : NumberField L := hL
  exact primitive_of_unramified_cover F e he hFL hLG hLu M hMo hfield r hM hd
    (fun s t => hval (R (s,t)) ⟨(s,t),rfl⟩) (fun s t => (hv s t).2)

set_option maxHeartbeats 280000 in
/-- A locally constant cochain invariant under inertia in both arguments and
valued in the unramified valuation units has zero genuine local Brauer class. -/
theorem nativeAbsoluteUnit_zero_of_unramified
    (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hF : localField F i ≤ unram p)
    (r : G → G → AbsoluteUnitTop B)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (hd : ∀ s t u : G, (AbsoluteUnitTop B).ρ s (r t u) -
      r (s*t) u + r s (t*u) - r s t = 0)
    (hv : ∀ s t : G, let x := (show Additive Aˣ from r s t).toMul.val
      e x ∈ unram p ∧ ‖e x‖ = 1)
    (hi : ∀ s t a b : G, padicClosureAut F e he a ∈ inertia p →
      padicClosureAut F e he b ∈ inertia p → r (s*a) (t*b) = r s t) :
    nativeAbsoluteUnitClass r hr hd = 0 := by
  let : IsGalois B A := ⟨⟩
  let : CompactSpace G := inferInstanceAs (CompactSpace (A ≃ₐ[B] A))
  obtain ⟨u,hu,hdu⟩ := unramified_absolute_primitive F e he hF r hr hd hv hi
  exact CasselsNativeCoboundaryScratch.nativeTwoClass_eq_zero_of_primitive
    (AbsoluteUnitTop B) r hr (absoluteUnitOrbit B) hd u hu hdu

#print axioms nativeAbsoluteUnit_zero_of_unramified

end CasselsUnramifiedZeroScratch
