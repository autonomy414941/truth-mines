module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries

/-!
# Stable Jacquet integrals on the actual upper unipotent
-/

@[expose] public section

open Matrix Set Topology Filter MeasureTheory Representation

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Exhaustion Whittaker.Genericity
open Whittaker.HaarIntegral Whittaker.Support Whittaker.SupportFiltration Whittaker.FlagOrbits

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "L" => (Fin.revPerm (n := n))
local notation "U" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L
local notation "μ" => inversionUnipotentHaar v L

def integrand (ψ : U →* ℂˣ) (f : Vπ) (u : U) : ℂ :=
  (ψ u : ℂ) * value v α (w₀ * u.val⁻¹) f

private theorem character_continuous (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U)) :
    Continuous ψ := by
  apply continuous_of_continuousAt_one ψ
  apply (tendsto_congr' ?_).mpr tendsto_const_nhds
  filter_upwards [hψ.mem_nhds ψ.ker.one_mem] with x hx
  exact hx.trans (map_one ψ).symm

theorem integrand_integrableOn (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U))
    (f : Vπ) (m : ℕ) :
    IntegrableOn (integrand v α ψ f) ((unipotentLevel v m : OpenSubgroup U) : Set U) μ := by
  have h₁ := Units.continuous_val.comp (character_continuous v ψ hψ)
  have h₂ : Continuous (fun u : U => w₀*u.val⁻¹) :=
    continuous_const.mul (continuous_inv.comp continuous_subtype_val)
  exact (h₁.mul (f.property.continuous.comp h₂)).continuousOn.integrableOn_compact
    (unipotentLevel_isCompact v m)

def partialIntegral (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U)) (m : ℕ) : Vπ →ₗ[ℂ] ℂ where
  toFun f := ∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U), integrand v α ψ f u ∂μ
  map_add' f g := by
    change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U), integrand v α ψ (f+g) u ∂μ) = _
    have he : integrand v α ψ (f+g) = integrand v α ψ f + integrand v α ψ g := by
      ext u
      simp only [integrand,map_add,Pi.add_apply,mul_add]
    rw [he]
    exact integral_add (integrand_integrableOn v α ψ hψ f m) (integrand_integrableOn v α ψ hψ g m)
  map_smul' c f := by
    have he : integrand v α ψ (c • f) = c • integrand v α ψ f := by
      ext u
      simp only [integrand,map_smul,Pi.smul_apply,smul_eq_mul]
      ring
    change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U), integrand v α ψ (c • f) u ∂μ) = _
    rw [he]
    exact integral_smul c _

private theorem integrand_translate (ψ : U →* ℂˣ) (a u : U) (f : Vπ) :
    integrand v α ψ (twistedSeries v α ψ a f) u = integrand v α ψ f (a⁻¹*u) := by
  unfold integrand
  rw [twistedSeries_value,map_mul,map_inv,Units.val_mul,Subgroup.coe_mul,Subgroup.coe_inv,
    _root_.mul_inv_rev,inv_inv,mul_assoc]
  ring

theorem partialIntegral_invariant (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U)) (m : ℕ)
    (a : U) (ha : a ∈ unipotentLevel v m) (f : Vπ) :
    partialIntegral v α ψ hψ m (twistedSeries v α ψ a f) = partialIntegral v α ψ hψ m f := by
  let J := unipotentLevel (n := n) v m
  let S : Set U := (J : Set U)
  have hmeas : MeasurableSet S := J.isOpen.measurableSet
  have hm (u : U) : a⁻¹*u ∈ S ↔ u ∈ S := by
    change a⁻¹*u ∈ J ↔ u ∈ J
    constructor
    · intro hu
      simpa [mul_assoc] using J.mul_mem ha hu
    · intro hu
      exact J.mul_mem (J.inv_mem ha) hu
  change (∫ u in S, integrand v α ψ (twistedSeries v α ψ a f) u ∂μ) =
    ∫ u in S, integrand v α ψ f u ∂μ
  rw [← integral_indicator hmeas,← integral_indicator hmeas]
  calc
    _ = ∫ u, S.indicator (integrand v α ψ f) (a⁻¹*u) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      change S.indicator (integrand v α ψ (twistedSeries v α ψ a f)) u =
        S.indicator (integrand v α ψ f) (a⁻¹*u)
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu,Set.indicator_of_mem ((hm u).mpr hu),integrand_translate]
      · simp [hu,not_congr (hm u)]
    _ = _ := integral_mul_left_eq_self _ _

private theorem eventual_kills_coinvariantKer (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U))
    (z : Vπ) (hz : z ∈ Coinvariants.ker (twistedSeries v α ψ)) :
    ∀ᶠ m in atTop, partialIntegral v α ψ hψ m z = 0 := by
  classical
  let ρ := twistedSeries v α ψ
  obtain ⟨S,hS,hzS⟩ := Submodule.mem_span_finite_of_mem_span hz
  have hgen (s : S) : ∃ a : U, ∃ f : Vπ, s.val = ρ a f - f := by
    obtain ⟨⟨a,f⟩,he⟩ := hS s.property
    exact ⟨a,f,he.symm⟩
  choose a f hdef using hgen
  have heach : ∀ᶠ m in atTop, ∀ s : S, a s ∈ unipotentLevel v m := by
    have hall := (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set S).Finite)).2
      (fun s _ => eventually_mem_unipotentLevel v (a s))
    filter_upwards [hall] with m hm s
    exact hm s (Set.mem_univ _)
  filter_upwards [heach] with m hm
  let I := partialIntegral v α ψ hψ m
  have hspan : Submodule.span ℂ (S : Set Vπ) ≤ LinearMap.ker I := by
    apply Submodule.span_le.mpr
    intro s hs
    have he : s = ρ (a ⟨s,hs⟩) (f ⟨s,hs⟩)-f ⟨s,hs⟩ := hdef ⟨s,hs⟩
    have hinv := partialIntegral_invariant v α ψ hψ m (a ⟨s,hs⟩) (hm ⟨s,hs⟩) (f ⟨s,hs⟩)
    change I s = 0
    calc
      I s = I (ρ (a ⟨s,hs⟩) (f ⟨s,hs⟩)-f ⟨s,hs⟩) := congrArg I he
      _ = 0 := (map_sub I _ _).trans (sub_eq_zero.mpr hinv)
  exact hspan hzS

private theorem partialIntegral_eventually_openCell (ψ : U →* ℂˣ)
    (hψ : IsOpen (ψ.ker : Set U)) (z : openCellSpace v α) :
    ∀ᶠ m in atTop, partialIntegral v α ψ hψ m z.val = jacquetIntegral v α ψ hψ z := by
  obtain ⟨m₀,hm₀⟩ := exists_unipotentLevel_of_compact v (openCell_support_eq_compact_preimage v α z)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U), jacquetIntegrand v α ψ z u ∂μ) =
     ∫ u, jacquetIntegrand v α ψ z u ∂μ
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hv : value v α (w₀*u.val⁻¹) z.val = 0 := by
    by_contra hne
    exact hu (unipotentLevel_monotone v hm (hm₀ hne))
  change (ψ u : ℂ)*value v α (w₀*u.val⁻¹) z.val = 0
  rw [hv,mul_zero]

attribute [local irreducible] partialIntegral in
private theorem partialIntegral_eventually_of_openCellRep (ψ : U →* ℂˣ)
    (hopen : IsOpen (ψ.ker : Set U)) (f : Vπ) (z : openCellSpace v α)
    (hk : f-z.val ∈ Coinvariants.ker (twistedSeries v α ψ)) :
    ∀ᶠ m in atTop, partialIntegral v α ψ hopen m f = jacquetIntegral v α ψ hopen z := by
  filter_upwards [eventual_kills_coinvariantKer v α ψ hopen (f-z.val) hk,
    partialIntegral_eventually_openCell v α ψ hopen z] with m hm hm'
  have hp : partialIntegral v α ψ hopen m f = partialIntegral v α ψ hopen m z.val :=
    sub_eq_zero.mp ((map_sub (partialIntegral v α ψ hopen m) f z.val).symm.trans hm)
  exact hp.trans hm'

private theorem open_representative_surj (ψ : U →* ℂˣ) (hψ : SmoothGeneric ψ) :
    Function.Surjective (fun z : openCellSpace v α => principalCoinvariantMk v α ψ z.val) := by
  intro q
  obtain ⟨c,hc⟩ := openInclusion_coinvariants_surjective v α ψ hψ q
  obtain ⟨z,hz⟩ := Coinvariants.mk_surjective (openCellSeries v α ψ) c
  refine ⟨z,?_⟩
  have hl := (openCoinvariantMap_mk v α ψ z).symm
  have hr := (congrArg (openCoinvariantMap v α ψ) hz).trans hc
  exact hl.trans hr

private theorem openCell_integral_mk_eq (ψ : U →* ℂˣ)
    (hopen : IsOpen (ψ.ker : Set U)) (hψ : SmoothGeneric ψ) (f : openCellSpace v α) :
    jacquetIntegral v α ψ hopen f =
      whittakerCoinvariantsEquiv v α ψ hψ (principalCoinvariantMk v α ψ f.val) :=
  (whittakerFunctional_openCell v α ψ hψ f).symm

private theorem subs_in_ker_of_eq_mk {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ V) {f g : V} (h : P.mkQ f = P.mkQ g) : f-g ∈ P := by
  apply (Submodule.Quotient.mk_eq_zero P).mp
  change P.mkQ (f-g) = 0
  rw [map_sub,h,sub_self]

private theorem principal_sub_in_ker (ψ : U →* ℂˣ) (f g : Vπ)
    (h : principalCoinvariantMk v α ψ f = principalCoinvariantMk v α ψ g) :
    f-g ∈ Coinvariants.ker (G := U) (V := Vπ) (twistedSeries v α ψ) :=
  subs_in_ker_of_eq_mk (Coinvariants.ker (G := U) (V := Vπ) (twistedSeries v α ψ)) h

theorem whittakerFunctional_eventually_partialIntegral (ψ : U →* ℂˣ)
    (hopen : IsOpen (ψ.ker : Set U)) (hψ : SmoothGeneric ψ) (f : Vπ) :
    ∀ᶠ m in atTop, partialIntegral v α ψ hopen m f = whittakerFunctional v α ψ hψ f := by
  obtain ⟨z,hz⟩ := open_representative_surj v α ψ hψ (principalCoinvariantMk v α ψ f)
  have hc : f-z.val ∈ Coinvariants.ker (G := U) (V := Vπ) (twistedSeries v α ψ) :=
    principal_sub_in_ker v α ψ f z.val hz.symm
  have hstable := partialIntegral_eventually_of_openCellRep v α ψ hopen f z hc
  have hLambda := openCell_integral_mk_eq v α ψ hopen hψ z
  have hq := congrArg (fun x : Coinvariants (G := U) (V := Vπ) (twistedSeries v α ψ) =>
    whittakerCoinvariantsEquiv v α ψ hψ x) hz
  have he : jacquetIntegral v α ψ hopen z = whittakerFunctional v α ψ hψ f :=
    hLambda.trans hq
  exact hstable.mono fun _ hm => hm.trans he

end StableJacquet
