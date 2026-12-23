module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.FlagOrbits
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.SupportFiltration

/-!
# The normalized Jacquet integral and an actual open-cell witness
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

open Matrix Set Topology Representation MeasureTheory Filter
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open Exhaustion FlagGeometry DoubleCells
open Genericity FlagOrbits FreeOpenOrbit
open SmoothAveraging Support


namespace HaarIntegral

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "L" => Fin.revPerm (n := n)
local notation "Nv" => inversionUnipotent Fv L
local notation "Xv" => Flag n Fv
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "C" => flagCell (F := Fv) L
local notation "μ" => inversionUnipotentHaar v L
local notation "w₀" => Gn.perm Fv L

def openCellSpace : Submodule ℂ Vπ := supportedSpace v α C

instance (priority := high) openCellSpaceAddCommGroup : AddCommGroup ↥(openCellSpace v α) :=
  @Submodule.addCommGroup ℂ Vπ inferInstance inferInstance inferInstance (openCellSpace v α)


def openCellSeries (ψ : Nv →* ℂˣ) : Representation ℂ Nv ↥(openCellSpace v α) :=
  Representation.subrepresentation (twistedSeries v α ψ) _ fun u _f hf =>
    supportedSpace_stable v α ψ C (fun t _ h => smul_mem_flagCell L t h) u hf

theorem openCellSeries_isSmooth (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    IsSmooth (G := Nv) (V := ↥(openCellSpace v α)) (openCellSeries v α ψ) := by
  intro f
  have he : {u : Nv | openCellSeries v α ψ u f = f} =
      {u : Nv | (twistedSeries v α ψ) u f.val = f.val} := by
    ext u
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [he]
  exact twistedSeries_smooth v α ψ hψ f.val

theorem continuous_character_of_open_ker (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) : Continuous ψ := by
  apply continuous_of_continuousAt_one ψ
  have h : ∀ᶠ u : Nv in 𝓝 1, ψ u = ψ 1 :=
    by
      filter_upwards [hψ.mem_nhds (ψ.ker.one_mem)] with u hu
      exact hu.trans (map_one ψ).symm
  exact (tendsto_congr' h).mpr tendsto_const_nhds

/-- The one Jacquet integrand on the full principal series, in inverse
orbit coordinates and for the existing normalized Haar measure. -/
def jacquetIntegrand (ψ : Nv →* ℂˣ) (f : Vπ) (u : Nv) : ℂ :=
  (ψ u : ℂ) * value v α (w₀ * u.val⁻¹) f

theorem jacquetIntegrand_continuous (ψ : Nv →* ℂˣ)
    (hψ : IsOpen (ψ.ker : Set Nv)) (f : Vπ) :
    Continuous (jacquetIntegrand v α ψ f) := by
  have h₁ : Continuous (fun u : Nv => (ψ u : ℂ)) :=
    Units.continuous_val.comp (continuous_character_of_open_ker v ψ hψ)
  have harg : Continuous (fun u : Nv => w₀ * u.val⁻¹) :=
    continuous_const.mul (continuous_inv.comp continuous_subtype_val)
  exact h₁.mul (f.property.continuous.comp harg)

theorem jacquetIntegrand_add (ψ : Nv →* ℂˣ) (f g : Vπ) :
    jacquetIntegrand v α ψ (f + g) =
      jacquetIntegrand v α ψ f + jacquetIntegrand v α ψ g := by
  funext u
  simp only [jacquetIntegrand, map_add, Pi.add_apply, mul_add]

theorem jacquetIntegrand_smul (ψ : Nv →* ℂˣ) (c : ℂ) (f : Vπ) :
    jacquetIntegrand v α ψ (c • f) = c • jacquetIntegrand v α ψ f := by
  funext u
  simp only [jacquetIntegrand, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem jacquetIntegrand_translate (ψ : Nv →* ℂˣ) (a u : Nv) (f : Vπ) :
    jacquetIntegrand v α ψ (twistedSeries v α ψ a f) u =
      jacquetIntegrand v α ψ f (a⁻¹ * u) := by
  unfold jacquetIntegrand
  rw [twistedSeries_value, map_mul, map_inv, Units.val_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    _root_.mul_inv_rev, inv_inv, mul_assoc]
  ring

/-- Pull a compact set contained in the open cell back through the
actual longest-orbit homeomorphism. -/
theorem longestOrbit_compact_preimage {S : Set Xv} (hS : IsCompact S) (hSC : S ⊆ C) :
    IsCompact {u : Nv | leftFlag (w₀ * u.val⁻¹) ∈ S} := by
  let e := longestOrbitHomeomorph (n := n) v
  let T : Set C := (Subtype.val : C → Xv) ⁻¹' S
  have hT : IsCompact T := by
    apply Subtype.isCompact_iff.mpr
    change IsCompact ((Subtype.val : C → Xv) '' ((Subtype.val : C → Xv) ⁻¹' S))
    rw [Set.image_preimage_eq_of_subset]
    · exact hS
    · simpa only [Subtype.range_coe] using hSC
  have hc : IsCompact (e ⁻¹' T) := e.isCompact_preimage.mpr hT
  convert hc using 1
  ext u
  change _ ↔ (e u).val ∈ S
  rw [longestOrbitHomeomorph_val]
  rfl

theorem openCell_support_eq_compact_preimage (f : ↥(openCellSpace v α)) :
    IsCompact {u : Nv | value v α (w₀ * u.val⁻¹) f.val ≠ 0} := by
  have hc := longestOrbit_compact_preimage v (flagSupport_isCompact v α f.val)
    ((mem_supportedSpace_iff v α C f.val).mp f.property)
  convert hc using 1
  ext u
  exact (leftFlag_mem_flagSupport v α f.val (w₀ * u.val⁻¹)).symm

/-- A cutoff containing the orbit preimage of the flag support computes the
full integral. This works for both a single vector and a uniform family. -/
theorem setIntegral_jacquetIntegrand_eq (ψ : Nv →* ℂˣ) (f : Vπ)
    {S : Set Xv} {D : Set Nv} (hS : flagSupport v α f ⊆ S)
    (hD : {u : Nv | leftFlag (w₀ * u.val⁻¹) ∈ S} ⊆ D) :
    (∫ u in D, jacquetIntegrand v α ψ f u ∂μ) =
      ∫ u, jacquetIntegrand v α ψ f u ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hv : value v α (w₀ * u.val⁻¹) f = 0 := by
    by_contra hn
    exact hu (hD (hS ((leftFlag_mem_flagSupport v α f (w₀ * u.val⁻¹)).mpr hn)))
  simp [jacquetIntegrand, hv]

theorem jacquetIntegrand_integrable (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) (f : ↥(openCellSpace v α)) :
    Integrable (jacquetIntegrand v α ψ f) μ := by
  apply (jacquetIntegrand_continuous v α ψ hψ f.val).integrable_of_hasCompactSupport
  change IsCompact (closure (Function.support (jacquetIntegrand v α ψ f)))
  have he : Function.support (jacquetIntegrand v α ψ f) =
      {u : Nv | value v α (w₀ * u.val⁻¹) f.val ≠ 0} := by
    ext u
    exact mul_ne_zero_iff.trans ⟨fun h => h.2,fun h => ⟨(ψ u).ne_zero,h⟩⟩
  rw [he]
  exact (openCell_support_eq_compact_preimage v α f).closure

def jacquetIntegral (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) : ↥(openCellSpace v α) →ₗ[ℂ] ℂ where
  toFun f := ∫ u, jacquetIntegrand v α ψ f u ∂μ
  map_add' f g := by
    change (∫ u, jacquetIntegrand v α ψ (f.val + g.val) u ∂μ) = _
    rw [jacquetIntegrand_add]
    exact integral_add (jacquetIntegrand_integrable v α ψ hψ f)
      (jacquetIntegrand_integrable v α ψ hψ g)
  map_smul' c f := by
    change (∫ u, jacquetIntegrand v α ψ (c • f.val) u ∂μ) =
      c • (∫ u, jacquetIntegrand v α ψ f.val u ∂μ)
    rw [jacquetIntegrand_smul]
    exact integral_smul c _

theorem jacquetIntegral_invariant (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) (a : Nv) (f : ↥(openCellSpace v α)) :
    jacquetIntegral v α ψ hψ (openCellSeries v α ψ a f) = jacquetIntegral v α ψ hψ f := by
  change (∫ u, jacquetIntegrand v α ψ (twistedSeries v α ψ a f.val) u ∂μ) = _
  simp_rw [jacquetIntegrand_translate]
  exact integral_mul_left_eq_self _ _

end HaarIntegral

end

section

open Matrix Set Topology Representation MeasureTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
open scoped ENNReal
open FlagGeometry DoubleCells FlagOrbits FreeOpenOrbit
open Support HaarIntegral


namespace Witness

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "L" => Fin.revPerm (n := n)
local notation "Nv" => inversionUnipotent Fv L
local notation "Xv" => Flag n Fv
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Bv" => upperBorel (F := Fv) n
local notation "C" => flagCell (F := Fv) L
local notation "μ" => inversionUnipotentHaar v L
local notation "w₀" => Gn.perm Fv L


def seedNeighborhood (ψ : Nv →* ℂˣ) : Subgroup Nv := inversionUnipotentIntegers v L ⊓ ψ.ker

theorem seedNeighborhood_open (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    IsOpen (seedNeighborhood v ψ : Set Nv) :=
  (inversionUnipotentIntegers_isOpen v L).inter hψ

theorem seedNeighborhood_compact (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    IsCompact (seedNeighborhood v ψ : Set Nv) :=
  (inversionUnipotentIntegers_isCompact v L).inter_right (ψ.ker.isClosed_of_isOpen hψ)

def seedSet (ψ : Nv →* ℂˣ) : Set Xv :=
  (fun u : Nv => leftFlag (w₀ * u.val⁻¹)) '' (seedNeighborhood v ψ : Set Nv)

theorem seedSet_subset_openCell (ψ : Nv →* ℂˣ) : seedSet v ψ ⊆ C := by
  rintro _ ⟨u,_,rfl⟩
  change leftFlag (w₀ * u.val⁻¹) ∈ C
  rw [← longestOrbitHomeomorph_val v u]
  exact (longestOrbitHomeomorph v u).property

theorem seedSet_clopen (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) : IsClopen (seedSet v ψ) := by
  let e := longestOrbitHomeomorph (n := n) v
  have h : (fun u : Nv => leftFlag (w₀ * u.val⁻¹)) =
      (Subtype.val : C → Xv) ∘ e := by
    funext u
    exact (longestOrbitHomeomorph_val v u).symm
  constructor
  · exact ((seedNeighborhood_compact v ψ hψ).image (h ▸
      (continuous_subtype_val.comp e.continuous))).isClosed
  · change IsOpen ((fun u : Nv => leftFlag (w₀ * u.val⁻¹)) '' _)
    rw [h,Set.image_comp]
    exact (longest_flagCell_isOpen (F := Fv) (n := n)).isOpenMap_subtype_val _
      (e.isOpenMap _ (seedNeighborhood_open v ψ hψ))

def compactFlagIndicator (S : Set Xv) (hS : IsClopen S) :
    compactPictureSpace (n := n) v := by
  let l : LocallyConstant Xv ℂ := (LocallyConstant.const Xv (1 : ℂ)).indicator hS
  let kq : Kv → Xv := fun k => leftFlag k.val
  have hcont : Continuous kq :=
    leftFlag_isOpenQuotientMap.continuous.comp continuous_subtype_val
  exact ⟨l ∘ kq, l.isLocallyConstant.comp_continuous hcont,
    fun b hb k => congrArg l (leftFlag_borel_mul b k.val)⟩

theorem compactFlagIndicator_apply (S : Set Xv) (hS : IsClopen S) (k : Kv) :
    (compactFlagIndicator v S hS).val k =
      S.indicator (fun _ : Xv => (1 : ℂ)) (leftFlag k.val) := rfl

/-- Nonzero open-cell vector constructed in the existing compact picture,
with precisely controlled values on the true unipotent orbit. -/
def seedVector (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) : ↥(openCellSpace v α) := by
  let S := seedSet v ψ
  let p := compactFlagIndicator v S (seedSet_clopen v ψ hψ)
  refine ⟨compactExtend v α p,?_⟩
  intro g hg
  obtain ⟨b,hb,k,hk,rfl⟩ := finitePlace_iwasawa n v g
  let b' : Bv := ⟨b,hb⟩
  let k' : Kv := ⟨k,hk⟩
  change (compactExtend v α p).val.val (b'.val*k'.val) = 0
  have hnot : leftFlag k ∉ S := fun he => hg
    ((leftFlag_borel_mul b' k).symm ▸ seedSet_subset_openCell v ψ he)
  rw [compactExtend_at_bk v α p b' k',compactFlagIndicator_apply,
    Set.indicator_of_notMem hnot,mul_zero]

theorem seedVector_value (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) (u : Nv) :
    value v α (w₀ * u.val⁻¹) (seedVector v α ψ hψ).val =
      (seedNeighborhood v ψ : Set Nv).indicator (fun _ => (1 : ℂ)) u := by
  classical
  let S := seedSet v ψ
  let p := compactFlagIndicator v S (seedSet_clopen v ψ hψ)
  by_cases hu : u ∈ seedNeighborhood v ψ
  · have huw : u.val ∈ Kv := hu.1
    let k : Kv := ⟨w₀*u.val⁻¹,(finitePlaceIntegralSubgroup n v).mul_mem
      (perm_mem_finitePlaceIntegralSubgroup v L) ((finitePlaceIntegralSubgroup n v).inv_mem huw)⟩
    have hq : leftFlag k.val ∈ S := ⟨u,hu,rfl⟩
    have he : (compactExtend v α p).val.val k.val = p.val k := by
      exact compactExtend_at_compact v α p k
    change (compactExtend v α p).val.val k.val = _
    rw [he,compactFlagIndicator_apply,Set.indicator_of_mem hq,Set.indicator_of_mem hu]
  · have hq : leftFlag (w₀*u.val⁻¹) ∉ S := by
      rintro ⟨t,ht,he⟩
      have htu : t = u := longest_orbit_injective he
      exact hu (htu ▸ ht)
    obtain ⟨b,hb,k,hk,he⟩ := finitePlace_iwasawa n v (w₀*u.val⁻¹)
    let b' : Bv := ⟨b,hb⟩
    let k' : Kv := ⟨k,hk⟩
    change w₀*u.val⁻¹ = b'.val*k'.val at he
    have hnot : leftFlag k'.val ∉ S := by
      intro hk'
      apply hq
      simpa only [he,leftFlag_borel_mul] using hk'
    change (compactExtend v α p).val.val (w₀*u.val⁻¹) = _
    rw [he,compactExtend_at_bk v α p b' k',compactFlagIndicator_apply,
      Set.indicator_of_notMem hnot,Set.indicator_of_notMem hu,mul_zero]

theorem seedVector_integral (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    jacquetIntegral v α ψ hψ (seedVector v α ψ hψ) =
      Measure.real μ (seedNeighborhood v ψ) • (1 : ℂ) := by
  have he : jacquetIntegrand v α ψ (seedVector v α ψ hψ) =
      (seedNeighborhood v ψ : Set Nv).indicator (fun _ => (1 : ℂ)) := by
    funext u
    unfold jacquetIntegrand
    rw [seedVector_value]
    by_cases hu : u ∈ seedNeighborhood v ψ
    · have hp : ψ u = 1 := hu.2
      simp [Set.indicator_of_mem hu,hp]
    · simp [Set.indicator_of_notMem hu]
  change (∫ u, jacquetIntegrand v α ψ (seedVector v α ψ hψ) u ∂μ) = _
  rw [he,integral_indicator_const (1 : ℂ) (seedNeighborhood_open v ψ hψ).measurableSet]

theorem seedVector_integral_ne_zero (ψ : Nv →* ℂˣ) (hψ : IsOpen (ψ.ker : Set Nv)) :
    jacquetIntegral v α ψ hψ (seedVector v α ψ hψ) ≠ 0 := by
  have hpos : 0 < μ (seedNeighborhood v ψ) :=
    (seedNeighborhood_open v ψ hψ).measure_pos μ ⟨1,(seedNeighborhood v ψ).one_mem⟩
  have hfin : μ (seedNeighborhood v ψ) < ∞ :=
    (seedNeighborhood_compact v ψ hψ).measure_lt_top
  rw [seedVector_integral]
  exact smul_ne_zero (ne_of_gt (ENNReal.toReal_pos (ne_of_gt hpos) hfin.ne)) one_ne_zero

end Witness

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
