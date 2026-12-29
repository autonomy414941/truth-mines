module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalSphereWick

/-! # Exact vertex elimination on actual fundamental trace multigraphs

The local trace-sphere integral attaches independent SU(2) Haar
variables to vertices. Removing one vertex of even degree joins its
incident ports by all ordered pairings, with the exact spherical
normalization. Repeated edges and newly formed loops are retained.
-/

@[expose] public section

noncomputable section
open Finset _root_.MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace
open TruthMines.Core.Probability.VonMisesFisher

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

/-- Relative trace in the defining SU(2) representation. -/
def relativeTrace (g h : SUN 2) : ℝ := (g*h⁻¹).val.trace.re

theorem continuous_relativeTrace : Continuous (fun gh : SUN 2 × SUN 2 => relativeTrace gh.1 gh.2) := by
  have hf : Continuous (fun gh : SUN 2 × SUN 2 => (su2SphereCoordinate gh.1).val) :=
    continuous_subtype_val.comp (continuous_su2SphereCoordinate.comp continuous_fst)
  have hg : Continuous (fun gh : SUN 2 × SUN 2 => (su2SphereCoordinate gh.2).val) :=
    continuous_subtype_val.comp (continuous_su2SphereCoordinate.comp continuous_snd)
  have he : (fun gh : SUN 2 × SUN 2 => relativeTrace gh.1 gh.2) =
      fun gh => 2*inner ℝ (su2SphereCoordinate gh.1).val (su2SphereCoordinate gh.2).val :=
    funext (fun gh => relative_fundamental_trace ..)
  rw [he]
  exact continuous_const.mul (hf.inner hg)

@[simp] theorem relativeTrace_self (g : SUN 2) : relativeTrace g g=2 := by
  simp [relativeTrace]

theorem relativeTrace_symm (g h : SUN 2) : relativeTrace g h=relativeTrace h g := by
  unfold relativeTrace
  rw [relative_fundamental_trace,relative_fundamental_trace,real_inner_comm]

variable {E : Type*} [Fintype E]

/-- Product of relative traces on a genuine finite edge-indexed
multigraph. Parallel edges and loops remain separate factors. -/
def relativeTraceGraphProduct {n : ℕ} (a b : E → Fin n) (u : Fin n → SUN 2) : ℝ :=
  ∏ e,relativeTrace (u (a e)) (u (b e))

theorem continuous_relativeTraceGraphProduct {n : ℕ} (a b : E → Fin n) :
    Continuous (relativeTraceGraphProduct a b) := by
  change Continuous (fun u : Fin n → SUN 2 => ∏ e : E,relativeTrace (u (a e)) (u (b e)))
  apply continuous_finsetProd
  intro e _
  have ha : Continuous (fun u : Fin n → SUN 2 => u (a e)) := continuous_apply (a e)
  have hb : Continuous (fun u : Fin n → SUN 2 => u (b e)) := continuous_apply (b e)
  exact continuous_relativeTrace.comp (ha.prodMk hb)

local notation "Haar" => sunHaar 2

/-- The exact integral on independent vertex Haar variables. -/
def relativeTraceGraphMoment {n : ℕ} (a b : E → Fin n) : ℝ :=
  ∫ u,relativeTraceGraphProduct a b u ∂Measure.pi (fun _ : Fin n => Haar)

variable {n k : ℕ} (a b : E → Fin n) (v : Fin (k+k) → Fin n)

/-- Attaching an even-degree star at vertex zero; all old edges are
shifted by one. All star edges have their target at the new vertex. -/
def starSrc : E ⊕ Fin (k+k) → Fin (n+1) :=
  Sum.elim (fun e => (a e).succ) (fun j => (v j).succ)

def starDst : E ⊕ Fin (k+k) → Fin (n+1) :=
  Sum.elim (fun e => (b e).succ) (fun _j => 0)

/-- Join the two halves of an ordered permuted set of star ports.
Any coincident neighboring vertices produce a genuine loop factor. -/
def contractedSrc (σ : Equiv.Perm (Fin (k+k))) : E ⊕ Fin k → Fin n :=
  Sum.elim a (fun i => v (σ (Fin.castAdd k i)))

def contractedDst (σ : Equiv.Perm (Fin (k+k))) : E ⊕ Fin k → Fin n :=
  Sum.elim b (fun i => v (σ (Fin.natAdd k i)))

private theorem starMoment_eq_iterated :
    relativeTraceGraphMoment (starSrc a v) (starDst b (k:=k)) =
      ∫ u : Fin n→SUN 2,
        relativeTraceGraphProduct a b u *
          (∫ h : SUN 2,∏ j,relativeTrace (u (v j)) h ∂Haar)
      ∂Measure.pi (fun _ : Fin n => Haar) := by
  let f (z : SUN 2 × (Fin n→SUN 2)) := relativeTraceGraphProduct a b z.2*
    ∏ j,relativeTrace (z.2 (v j)) z.1
  have hrest : Continuous (fun z : SUN 2 × (Fin n→SUN 2) =>
      relativeTraceGraphProduct a b z.2) :=
    (continuous_relativeTraceGraphProduct a b).comp continuous_snd
  have hstar : Continuous (fun z : SUN 2 × (Fin n→SUN 2) =>
      ∏ j,relativeTrace (z.2 (v j)) z.1) := by
    apply continuous_finsetProd
    intro j _
    have hj : Continuous (fun z : SUN 2 × (Fin n→SUN 2) => z.2 (v j)) :=
      (continuous_apply (v j)).comp continuous_snd
    have hh : Continuous (fun z : SUN 2 × (Fin n→SUN 2) => z.1) := continuous_fst
    exact continuous_relativeTrace.comp (hj.prodMk hh)
  have hf : Continuous f := hrest.mul hstar
  have hi := hf.integrable_of_hasCompactSupport
    (μ:=(Haar).prod (Measure.pi (fun _ : Fin n => Haar))) (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ z, f z ∂(Haar).prod (Measure.pi (fun _ : Fin n => Haar)) := by
      unfold relativeTraceGraphMoment
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Haar) 0).symm).integral_comp']
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [relativeTraceGraphProduct,starSrc,starDst,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,
        cast_eq,Fin.cons_zero,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,f]
    _ = ∫ u : Fin n→SUN 2, ∫ h, f (h,u) ∂Haar ∂Measure.pi (fun _ : Fin n => Haar) :=
      integral_prod_symm _ hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [f,integral_const_mul]

private theorem starPoint_contraction (u : Fin n → SUN 2) :
    ((k+k).factorial:ℝ)*(∫ h : SUN 2,∏ j,relativeTrace (u (v j)) h ∂Haar) =
      (2:ℝ)^k*axialMoment 4 (k+k)*
        ∑ σ : Equiv.Perm (Fin (k+k)),∏ i : Fin k,
          relativeTrace (u (v (σ (Fin.castAdd k i)))) (u (v (σ (Fin.natAdd k i)))) := by
  have hw := sunHaar_two_relative_trace_wick_ordered k (fun j => u (v j))
  change ((k+k).factorial:ℝ)*(∫ h,∏ j,(u (v j)*h⁻¹).val.trace.re ∂Haar) = _
  rw [hw]
  have hpair :
      (∑ σ : Equiv.Perm (Fin (k+k)),∏ i : Fin k,
          relativeTrace (u (v (σ (Fin.castAdd k i)))) (u (v (σ (Fin.natAdd k i))))) =
        (2:ℝ)^k*orderedPairMoment k (fun j => (su2SphereCoordinate (u (v j))).val) := by
    simp only [relativeTrace,relative_fundamental_trace,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin,orderedPairMoment,mul_sum]
  rw [hpair,pow_add]
  ring

/-- Exact vertex Wick elimination for the actual trace-graph integral.
The factorial accounts for all ordered pairing multiplicities. -/
theorem relativeTraceGraphMoment_star_eliminate :
    ((k+k).factorial:ℝ)*relativeTraceGraphMoment (starSrc a v) (starDst b (k:=k)) =
      (2:ℝ)^k*axialMoment 4 (k+k)*
        ∑ σ : Equiv.Perm (Fin (k+k)),relativeTraceGraphMoment (contractedSrc a v σ) (contractedDst b v σ) := by
  rw [starMoment_eq_iterated]
  rw [← integral_const_mul]
  calc
    _ = ∫ u : Fin n→SUN 2,relativeTraceGraphProduct a b u*
        (((k+k).factorial:ℝ)*(∫ h : SUN 2,∏ j,relativeTrace (u (v j)) h ∂Haar))
        ∂Measure.pi (fun _ : Fin n => Haar) := by
      apply integral_congr_ae
      filter_upwards [] with u
      ring
    _ = ∫ u : Fin n→SUN 2,(2:ℝ)^k*axialMoment 4 (k+k)*
        ∑ σ : Equiv.Perm (Fin (k+k)),relativeTraceGraphProduct (contractedSrc a v σ) (contractedDst b v σ) u
        ∂Measure.pi (fun _ : Fin n => Haar) := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [starPoint_contraction v u]
      simp only [relativeTraceGraphProduct,Fintype.prod_sum_type,contractedSrc,contractedDst,
        Sum.elim_inl,Sum.elim_inr,Finset.mul_sum]
      apply sum_congr rfl
      intro σ _
      ring
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum]
      · rfl
      · intro σ _
        exact (continuous_relativeTraceGraphProduct _ _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)

/-- The exact rational coefficient for the ordered Wick elimination
in dimension four, valid in every even degree. -/
theorem relativeTraceGraphMoment_star_eliminate_rational :
    relativeTraceGraphMoment (starSrc a v) (starDst b (k:=k)) =
      (1/((2:ℝ)^k*(k.factorial:ℝ)*((k+1).factorial:ℝ)))*
        ∑ σ : Equiv.Perm (Fin (k+k)),relativeTraceGraphMoment (contractedSrc a v σ) (contractedDst b v σ) := by
  have hgamma : Real.Gamma ((4:ℝ)/2+k) = ((k+1).factorial:ℝ) := by
    rw [show (4:ℝ)/2+k = ((k+1:ℕ):ℝ)+1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (k+1)
  have hgamma2 : Real.Gamma ((4:ℝ)/2)=1 := by
    rw [show (4:ℝ)/2=(1:ℝ)+1 by norm_num]
    simpa using Real.Gamma_nat_eq_factorial 1
  have he := axialMoment_even_factorial 4 k
  unfold evenCoefficient at he
  change axialMoment 4 (2*k) / ((2*k).factorial:ℝ) =
    Real.Gamma ((4:ℝ)/2)/(4^k*(k.factorial:ℝ)*Real.Gamma ((4:ℝ)/2+k)) at he
  rw [hgamma,hgamma2,show 2*k=k+k by omega] at he
  have hfact : ((k+k).factorial:ℝ) ≠ 0 := by positivity
  calc
    _ = ((k+k).factorial:ℝ)⁻¹*(((k+k).factorial:ℝ)*
        relativeTraceGraphMoment (starSrc a v) (starDst b (k:=k))) := by field_simp
    _ = (2:ℝ)^k*(axialMoment 4 (k+k)/((k+k).factorial:ℝ))*
        ∑ σ : Equiv.Perm (Fin (k+k)),relativeTraceGraphMoment (contractedSrc a v σ) (contractedDst b v σ) := by
      rw [relativeTraceGraphMoment_star_eliminate]
      ring
    _ = _ := by
      rw [he]
      congr 1
      rw [show (4:ℝ)^k = (2:ℝ)^k*(2:ℝ)^k by rw [← mul_pow]; norm_num]
      field_simp

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
