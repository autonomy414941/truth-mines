module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Mirror
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpacetimeLaw
public import Mathlib.Logic.Function.DependsOn

/-!
# Local gauge-invariant test functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology

/-- Gauge-invariant continuous cylinder observables on the whole lattice.
No support restriction to a particular half-space is imposed yet. -/
def Local (N : ℕ) := {f : C(InfiniteGaugeConfig N, ℂ) //
  GaugeInvariant f ∧ ∃ S : Finset LinkZ4, DependsOn f S}

variable {N : ℕ}

namespace Local

def function (x : Local N) : C(InfiniteGaugeConfig N, ℂ) := x.val

theorem gauge (x : Local N) : GaugeInvariant x.function := x.property.1
theorem finite (x : Local N) : ∃ S : Finset LinkZ4, DependsOn x.function S := x.property.2

@[ext] theorem ext {x y : Local N} (h : ∀ u, x.function u = y.function u) : x = y :=
  Subtype.ext (ContinuousMap.ext h)

def shift (d : SiteZ4) (x : Local N) : Local N :=
  ⟨⟨fun u => x.function (latticeTranslate d u),
    x.function.continuous.comp (continuous_latticeTranslate d)⟩, by
    intro g u
    simp only [ContinuousMap.coe_mk, latticeTranslate_gauge]
    exact x.gauge _ _, by
    obtain ⟨S,hS⟩ := x.finite
    refine ⟨S.image (fun e => (e.1+d,e.2)), ?_⟩
    intro u v huv
    exact hS (fun e he => huv _ (Finset.mem_image_of_mem _ he))⟩

def diagonalReflect (i : Fin 3) (x : Local N) : Local N :=
  ⟨⟨fun u => x.function (mirror i u), x.function.continuous.comp (continuous_mirror i)⟩, by
    intro g u
    simp only [ContinuousMap.coe_mk, mirror_gauge]
    exact x.gauge _ _, by
    obtain ⟨S,hS⟩ := x.finite
    refine ⟨S.image (edge i), ?_⟩
    intro u v huv
    apply hS
    intro e he
    simp only [mirror, huv _ (Finset.mem_image_of_mem _ he)]⟩

private theorem axial_gauge {G : Type*} [Group G] (g : SiteZ4 → G) (u : LinkField G) :
    reflection (gaugeTransformZ4 g u) = gaugeTransformZ4 (g ∘ reflectSite) (reflection u) := by
  funext e
  rcases e with ⟨x,j⟩
  by_cases h : j = 0
  · subst j
    have h1 : shiftSiteZ4 (timeSite (-1) (reflectSite x)) 0 = reflectSite x := by
      funext k
      by_cases hk : k = 0
      · subst k; simp [timeSite, shiftSiteZ4, reflectSite]
      · simp [timeSite, shiftSiteZ4, reflectSite, hk]
    have h2 : reflectSite (shiftSiteZ4 x 0) = timeSite (-1) (reflectSite x) := by
      funext k
      by_cases hk : k = 0
      · subst k; simp [timeSite, shiftSiteZ4, reflectSite]; ring
      · simp [timeSite, shiftSiteZ4, reflectSite, hk]
    simp [reflection, gaugeTransformZ4, h1, h2, mul_assoc]
  · have he : reflectSite (shiftSiteZ4 x j) = shiftSiteZ4 (reflectSite x) j := by
      funext k
      by_cases hk : k = 0
      · subst k; simp [reflectSite, shiftSiteZ4, Ne.symm h]
      · by_cases hj : k = j
        · subst k; simp [reflectSite, shiftSiteZ4, h]
        · simp [reflectSite, shiftSiteZ4, hk, h, hj]
    simp [reflection, gaugeTransformZ4, h, he]

def axialReflect (x : Local N) : Local N :=
  ⟨⟨fun u => x.function (reflection u), x.function.continuous.comp continuous_reflection⟩, by
    intro g u
    simp only [ContinuousMap.coe_mk, axial_gauge]
    exact x.gauge _ _, by
    obtain ⟨S,hS⟩ := x.finite
    let a (e : LinkZ4) : LinkZ4 := (reflectSite e.1,e.2)
    let b (e : LinkZ4) : LinkZ4 := (timeSite (-1) (reflectSite e.1),e.2)
    refine ⟨S.image a ∪ S.image b, ?_⟩
    intro u v huv
    apply hS
    intro e he
    have ha := huv (a e) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    have hb := huv (b e) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    simp only [a,b] at ha hb
    simp only [reflection, ha, hb]⟩

theorem shift_apply (d : SiteZ4) (x : Local N) (u : InfiniteGaugeConfig N) :
    (shift d x).function u = x.function (latticeTranslate d u) := rfl

theorem axial_apply (x : Local N) (u : InfiniteGaugeConfig N) :
    x.axialReflect.function u = x.function (reflection u) := rfl

theorem diagonal_apply (i : Fin 3) (x : Local N) (u : InfiniteGaugeConfig N) :
    (diagonalReflect i x).function u = x.function (mirror i u) := rfl

end Local

end TruthMines.LatticeSpectralCondition.Wilson
