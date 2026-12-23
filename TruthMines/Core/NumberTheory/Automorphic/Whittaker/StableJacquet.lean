module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries

/-! # Stable Jacquet integration

For a smooth generic character, compact unipotent cutoff integrals eventually equal the
open-cell Haar-normalized Whittaker functional. This is not whole-group absolute integrability.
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

theorem integrand_integrableOn (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U))
    (f : Vπ) (m : ℕ) :
    IntegrableOn (jacquetIntegrand v α ψ f) ((unipotentLevel v m : OpenSubgroup U) : Set U) μ := by
  exact (jacquetIntegrand_continuous v α ψ hψ f).continuousOn.integrableOn_compact
    (unipotentLevel_isCompact v m)

def partialIntegral (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U)) (m : ℕ) : Vπ →ₗ[ℂ] ℂ where
  toFun f := ∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U), jacquetIntegrand v α ψ f u ∂μ
  map_add' f g := by
    change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U),
      jacquetIntegrand v α ψ (f + g) u ∂μ) = _
    rw [jacquetIntegrand_add]
    exact integral_add (integrand_integrableOn v α ψ hψ f m) (integrand_integrableOn v α ψ hψ g m)
  map_smul' c f := by
    change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U),
      jacquetIntegrand v α ψ (c • f) u ∂μ) = _
    rw [jacquetIntegrand_smul]
    exact integral_smul c _

theorem partialIntegral_invariant (ψ : U →* ℂˣ) (hψ : IsOpen (ψ.ker : Set U)) (m : ℕ)
    (a : U) (ha : a ∈ unipotentLevel v m) (f : Vπ) :
    partialIntegral v α ψ hψ m (twistedSeries v α ψ a f) = partialIntegral v α ψ hψ m f := by
  let J := unipotentLevel (n := n) v m
  let S : Set U := (J : Set U)
  have hmeas : MeasurableSet S := J.isOpen.measurableSet
  have hm (u : U) : a⁻¹*u ∈ S ↔ u ∈ S := by
    change a⁻¹*u ∈ J ↔ u ∈ J
    exact J.toSubgroup.mul_mem_cancel_left (J.inv_mem ha)
  change (∫ u in S, jacquetIntegrand v α ψ (twistedSeries v α ψ a f) u ∂μ) =
    ∫ u in S, jacquetIntegrand v α ψ f u ∂μ
  rw [← integral_indicator hmeas,← integral_indicator hmeas]
  calc
    _ = ∫ u, S.indicator (jacquetIntegrand v α ψ f) (a⁻¹*u) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      change S.indicator (jacquetIntegrand v α ψ (twistedSeries v α ψ a f)) u =
        S.indicator (jacquetIntegrand v α ψ f) (a⁻¹*u)
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu,Set.indicator_of_mem ((hm u).mpr hu),jacquetIntegrand_translate]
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
  change (∫ u in ((unipotentLevel v m : OpenSubgroup U) : Set U), jacquetIntegrand v α ψ z.val u ∂μ) =
     ∫ u, jacquetIntegrand v α ψ z u ∂μ
  apply setIntegral_jacquetIntegrand_eq (S := flagSupport v α z.val)
    v α ψ z.val (Subset.refl _)
  intro u hu
  exact unipotentLevel_monotone v hm
    (hm₀ ((leftFlag_mem_flagSupport v α z.val (w₀ * u.val⁻¹)).mp hu))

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

private theorem principal_sub_in_ker (ψ : U →* ℂˣ) (f g : Vπ)
    (h : principalCoinvariantMk v α ψ f = principalCoinvariantMk v α ψ g) :
    f-g ∈ Coinvariants.ker (G := U) (V := Vπ) (twistedSeries v α ψ) :=
  (Submodule.Quotient.eq (Coinvariants.ker (G := U) (V := Vπ) (twistedSeries v α ψ))).mp h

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
