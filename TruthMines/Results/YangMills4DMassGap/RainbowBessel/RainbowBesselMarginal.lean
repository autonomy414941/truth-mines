module

public import TruthMines.Results.YangMills4DMassGap.RainbowBessel.RainbowColoring
public import TruthMines.Results.YangMills4DMassGap.RainbowBessel.ComplexStar
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.SingleLink
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.RealPressure

/-! # Exact four-colour conditional SU(2) Wilson Bessel marginal

On every even periodic four-lattice, all elementary plaquettes are
assigned to their unique link of the specified colour. The conditional
product-Haar integral is a product of entire normalized Bessel factors
of the native six-staple scale, with no residual exponential. In particular
the true unshifted Wilson partition is positive real on the specified
imaginary-axis interval. The lower bound is exponential in the actual
number of sites; only the interval is volume independent.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RainbowBessel

open TruthMines.Core.MeasureTheory.GaugeTheory

noncomputable section

open _root_.MeasureTheory Finset Filter Matrix
open WilsonGradient WilsonPolymer SU2WilsonBessel
open TruthMines.Core.Analysis.BesselKernels
open TruthMines.Core.Analysis.BesselEnvelopes
open scoped BigOperators Matrix

variable {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]

private theorem period_ge_two (hL : ∀ ν, 2 ∣ L ν) (i : Fin 4) : 2 ≤ L i :=
  Nat.le_of_dvd (NeZero.pos _) (hL i)

/-- The unique boundary link of the indicated colour; its construction uses
the actual four plaquette occurrences. -/
def colorRoot (hL : ∀ ν,2 ∣ L ν) (c : F4) (p : Plaquette4D L) :
    ForestLinkSub (rainbowClass hL c) := by
  let k := Classical.choose ((rainbowPlaquette_bijective hL p).2 c)
  exact ⟨plaquetteEdge p k,(mem_rainbowClass hL c _).mpr
    (Classical.choose_spec ((rainbowPlaquette_bijective hL p).2 c))⟩

private theorem colorRoot_occurrence (hL : ∀ ν,2 ∣ L ν) (c : F4) (p : Plaquette4D L) :
    ∃ k : Fin 4, plaquetteEdge p k=(colorRoot hL c p).1 :=
  ⟨Classical.choose ((rainbowPlaquette_bijective hL p).2 c),rfl⟩

theorem colorRoot_eq_of_mem (hL : ∀ ν,2 ∣ L ν) (c : F4) (p : Plaquette4D L)
    (i : Fin 4) (hi : plaquetteEdge p i ∈ rainbowClass hL c) :
    plaquetteEdge p i=(colorRoot hL c p).1 := by
  obtain ⟨k,hk⟩ := colorRoot_occurrence hL c p
  have hk' := (mem_rainbowClass hL c _).mp (colorRoot hL c p).2
  rw [← hk] at hk'
  have hik := (rainbowPlaquette_bijective hL p).1
    (((mem_rainbowClass hL c _).mp hi).trans hk'.symm)
  simpa [hik] using hk

private theorem colorRoot_fibre (hL : ∀ ν,2 ∣ L ν) (c : F4)
    (e : ForestLinkSub (rainbowClass hL c)) :
    Finset.univ.filter (fun p : Plaquette4D L => colorRoot hL c p=e) =
      sourceFaces ({e.1} : Finset (Link4D L)) := by
  ext p
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_sourceFaces,Finset.mem_singleton]
  constructor
  · intro hp
    obtain ⟨k,hk⟩ := colorRoot_occurrence hL c p
    exact ⟨k,hk.trans (congrArg Subtype.val hp)⟩
  · rintro ⟨i,hi⟩
    apply Subtype.ext
    have hm : plaquetteEdge p i∈rainbowClass hL c := hi.symm ▸ e.2
    exact (colorRoot_eq_of_mem hL c p i hm).symm.trans hi

private theorem integral_color_assemble (hL : ∀ ν,2 ∣ L ν) (c : F4)
    (F : GaugeConfig 2 L → ℂ) (hF : Integrable F (configHaar 2 L)) :
    (∫ U,F U ∂configHaar 2 L) =
      ∫ v : ChordLinkSub (rainbowClass hL c) → SUN 2,
        ∫ u : ForestLinkSub (rainbowClass hL c) → SUN 2,
          F (assembleForestChordCfg (rainbowClass hL c) u v)
            ∂forestHaar 2 (rainbowClass hL c) ∂chordHaar 2 (rainbowClass hL c) := by
  let C := rainbowClass hL c
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN 2) (InForest C)
  have hmp : MeasurePreserving e (configHaar 2 L) ((forestHaar 2 C).prod (chordHaar 2 C)) := by
    unfold configHaar forestHaar chordHaar
    exact measurePreserving_piEquivPiSubtypeProd _ _
  have he (p : (ForestLinkSub C → SUN 2) × (ChordLinkSub C → SUN 2)) :
      e.symm p=assembleForestChordCfg C p.1 p.2 := by
    funext d
    by_cases hd : d∈C
    · rw [assembleForestChordCfg_mem C _ _ hd]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
        (fun _ : Link4D L => SUN 2) (InForest C) p hd
    · rw [assembleForestChordCfg_notMem C _ _ hd]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
        (fun _ : Link4D L => SUN 2) (InForest C) p hd
  rw [← hmp.symm.integral_comp' F]
  have hI : Integrable (fun p => F (e.symm p)) ((forestHaar 2 C).prod (chordHaar 2 C)) :=
    hmp.symm.integrable_comp_of_integrable hF
  rw [integral_prod_symm _ hI]
  simp_rw [he]
  rfl

private theorem color_holonomy_eq_update (hL : ∀ ν,2 ∣ L ν) (c : F4)
    (u : ForestLinkSub (rainbowClass hL c) → SUN 2)
    (v : ChordLinkSub (rainbowClass hL c) → SUN 2)
    (p : Plaquette4D L) (e : ForestLinkSub (rainbowClass hL c))
    (hp : p∈sourceFaces ({e.1} : Finset (Link4D L))) :
    plaquetteHolonomy (assembleForestChordCfg (rainbowClass hL c) u v) p =
      plaquetteHolonomy (Function.update (forestChordEmbed (rainbowClass hL c) v) e.1 (u e)) p := by
  let C := rainbowClass hL c
  have hr : colorRoot hL c p=e := by
    rw [← colorRoot_fibre hL c e] at hp
    exact (Finset.mem_filter.mp hp).2
  apply plaquetteHolonomy_eq_of_edge_agreement p
  intro i
  by_cases hi : plaquetteEdge p i∈C
  · have he : plaquetteEdge p i=e.1 :=
      (colorRoot_eq_of_mem hL c p i hi).trans (congrArg Subtype.val hr)
    rw [he,Function.update_self,assembleForestChordCfg_mem C _ _ e.2]
  · have he : plaquetteEdge p i≠e.1 := fun h=>hi (h.symm ▸ e.2)
    rw [Function.update_of_ne he,assembleForestChordCfg_notMem C _ _ hi,
      forestChordEmbed_notMem C _ hi]

/-- Exact decomposition of the entire unshifted fundamental energy into
one six-staple term per link of the selected colour. -/
theorem rainbow_action_eq_staple_sum (hL : ∀ ν,2 ∣ L ν) (c : F4)
    (u : ForestLinkSub (rainbowClass hL c) → SUN 2)
    (v : ChordLinkSub (rainbowClass hL c) → SUN 2) :
    (∑ p : Plaquette4D L,halfTrace (plaquetteHolonomy
      (assembleForestChordCfg (rainbowClass hL c) u v) p)) =
      ∑ e : ForestLinkSub (rainbowClass hL c),
        ((u e).1 * linkStapleMatrix (forestChordEmbed (rainbowClass hL c) v) e.1).trace.re/2 := by
  let C := rainbowClass hL c
  let f (p : Plaquette4D L) :=
    halfTrace (plaquetteHolonomy (assembleForestChordCfg C u v) p)
  change (∑ p,f p)=_
  rw [← Finset.univ.sum_fiberwise (colorRoot hL c) f]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [colorRoot_fibre hL c e]
  have hj (p : Plaquette4D L) (hp : p∈sourceFaces ({e.1} : Finset (Link4D L))) :
      f p = ((u e).1 * (stapleOfPlaquette (forestChordEmbed C v) e.1 p).1).trace.re/2 := by
    unfold f halfTrace
    rw [color_holonomy_eq_update hL c u v p e hp,
      trace_re_plaquetteHolonomy_update (period_ge_two hL) _ _ _ hp]
  rw [Finset.sum_congr rfl hj,← Finset.sum_div]
  congr 1
  unfold linkStapleMatrix
  rw [Matrix.mul_sum]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.sum_apply,Complex.re_sum]
  rw [Finset.sum_comm]

private theorem integral_staple_bessel (z : ℂ) (U : GaugeConfig 2 L) (e : Link4D L) :
    (∫ g : SUN 2, Complex.exp (z*(((g.1 * linkStapleMatrix U e).trace.re/2 : ℝ):ℂ))
      ∂sunHaar 2) =
      (∑' k : ℕ,((z*(su2StapleScale U e:ℂ))^2/4)^k/((k.factorial:ℂ)*((k+1).factorial:ℂ))) := by
  have hM := su2StapleDirection_spec U e
  let r := su2StapleScale U e
  let V := su2StapleDirection U e
  have h (g : SUN 2) :
      (g.1 * linkStapleMatrix U e).trace.re/2 = r*halfTrace (g*V) := by
    rw [hM,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change r * ((g*V).1.trace.re)/2 = _
    unfold halfTrace
    ring
  have hφ : (fun g : SUN 2 => Complex.exp
      (z*(((g.1*linkStapleMatrix U e).trace.re/2:ℝ):ℂ))) =
      (fun g : SUN 2 => Complex.exp ((z*(r:ℂ))*(halfTrace (g*V):ℂ))) := by
    funext g
    rw [h,Complex.ofReal_mul]
    congr 1
    ring
  rw [hφ,integral_mul_right_eq_self (μ:=sunHaar 2)
    (fun g : SUN 2 => Complex.exp ((z*(r:ℂ))*(halfTrace g:ℂ))) V,
    integral_complex_exp_halfTrace]

/-- The exponent-free Bessel marginal of the actual unshifted SU(2)
Wilson partition on every even periodic four-torus. -/
theorem rainbow_bessel_marginal (hL : ∀ ν,2 ∣ L ν) (c : F4) (z : ℂ) :
    unshiftedWilsonPartition 2 L z =
      ∫ v : ChordLinkSub (rainbowClass hL c) → SUN 2,
        ∏ e : ForestLinkSub (rainbowClass hL c),
          (∑' k : ℕ,((z*(su2StapleScale (forestChordEmbed (rainbowClass hL c) v) e.1:ℂ))^2/4)^k/
              ((k.factorial:ℂ)*((k+1).factorial:ℂ)))
              ∂chordHaar 2 (rainbowClass hL c) := by
  let C := rainbowClass hL c
  let F (U : GaugeConfig 2 L) :=
    ∏ p : Plaquette4D L,Complex.exp (z*(halfTrace (plaquetteHolonomy U p):ℂ))
  have hF : Continuous F := by
    unfold F
    apply continuous_finsetProd
    intro p _
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_halfTrace.comp (continuous_plaquetteHolonomy p))))
  change (∫ U,F U ∂configHaar 2 L)=_
  rw [integral_color_assemble hL c F
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards [] with v
  have he (u : ForestLinkSub C → SUN 2) :
      F (assembleForestChordCfg C u v) =
        ∏ e : ForestLinkSub C,Complex.exp
          (z*((( (u e).1 * linkStapleMatrix (forestChordEmbed C v) e.1).trace.re/2:ℝ):ℂ)) := by
    unfold F
    rw [← Complex.exp_sum,← Complex.exp_sum]
    congr 1
    rw [← Finset.mul_sum,← Finset.mul_sum,← Complex.ofReal_sum,← Complex.ofReal_sum,
      rainbow_action_eq_staple_sum hL c u v]
  change (∫ u : ForestLinkSub C → SUN 2,F (assembleForestChordCfg C u v) ∂forestHaar 2 C)=_
  rw [funext he]
  let K (e : ForestLinkSub C) (g : SUN 2) :=
    Complex.exp (z*(((g.1*linkStapleMatrix (forestChordEmbed C v) e.1).trace.re/2:ℝ):ℂ))
  change (∫ u : ForestLinkSub C → SUN 2, ∏ e,K e (u e) ∂forestHaar 2 C)=_
  unfold forestHaar
  calc
    _ = ∏ e : ForestLinkSub C, ∫ g : SUN 2,K e g ∂sunHaar 2 :=
      integral_fintype_prod_eq_prod K
    _ = _ := by
      change (∏ e : ForestLinkSub C,∫ g : SUN 2,K e g ∂sunHaar 2) =
        ∏ e : ForestLinkSub C,(∑' k : ℕ,
          ((z*(su2StapleScale (forestChordEmbed C v) e.1:ℂ))^2/4)^k/
            ((k.factorial:ℂ)*((k+1).factorial:ℂ)))
      exact Finset.prod_congr rfl fun e _=>integral_staple_bessel z (forestChordEmbed C v) e.1

/-- On the entire closed interval |y|≤3/5, the unshifted partition is
positive real, with an explicit lower bound in the actual torus volume. -/
theorem unshiftedWilsonPartition_imaginary_positive (hL : ∀ ν,2 ∣ L ν) (c : F4)
    {y : ℝ} (hy : |y|≤3/5) :
    (unshiftedWilsonPartition 2 L ((y:ℂ)*Complex.I)).im=0 ∧
      (529/10000 : ℝ)^(Fintype.card (Site4D L)) ≤
        (unshiftedWilsonPartition 2 L ((y:ℂ)*Complex.I)).re ∧
      0 < (unshiftedWilsonPartition 2 L ((y:ℂ)*Complex.I)).re := by
  let C := rainbowClass hL c
  let r (v : ChordLinkSub C → SUN 2) (e : ForestLinkSub C) :=
    su2StapleScale (forestChordEmbed C v) e.1
  let G (v : ChordLinkSub C → SUN 2) := ∏ e : ForestLinkSub C,omega4 (y*r v e)
  have he (v : ChordLinkSub C → SUN 2) :
      (∏ e : ForestLinkSub C,(∑' k : ℕ,((((y:ℂ)*Complex.I)*(r v e:ℂ))^2/4)^k/
          ((k.factorial:ℂ)*((k+1).factorial:ℂ)))) = (G v:ℂ) := by
    unfold G
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun e _=>?_
    rw [show (y:ℂ)*Complex.I*(r v e:ℂ)=((y*r v e:ℝ):ℂ)*Complex.I by push_cast; ring,
      normalizedBesselSeries_one_imaginary]
  have hIntegral : unshiftedWilsonPartition 2 L ((y:ℂ)*Complex.I) =
      ((∫ v : ChordLinkSub C → SUN 2,G v ∂chordHaar 2 C : ℝ):ℂ) := by
    rw [rainbow_bessel_marginal hL c]
    change (∫ v : ChordLinkSub C → SUN 2,∏ e : ForestLinkSub C,
      (∑' k : ℕ,((((y:ℂ)*Complex.I)*(r v e:ℂ))^2/4)^k/
        ((k.factorial:ℂ)*((k+1).factorial:ℂ))) ∂chordHaar 2 C)=_
    rw [funext he,integral_complex_ofReal]
  rw [hIntegral,Complex.ofReal_im,Complex.ofReal_re]
  have hG : Continuous G := by
    unfold G
    apply continuous_finsetProd
    intro e _
    apply (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_omega4 x).continuousAt).comp
    apply continuous_const.mul
    exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
      (continuous_id.matrix_det.comp
        ((continuous_linkStapleMatrix e.1).comp (continuous_forestChordEmbed C))))
  have hg (v : ChordLinkSub C → SUN 2) : (529/10000 : ℝ)^(Fintype.card (Site4D L))≤G v := by
    have hc : Fintype.card (ForestLinkSub C)=Fintype.card (Site4D L) := by
      have hEc : ForestLinkSub C ≃ (↥C) :=
        { toFun:=fun e=>⟨e.1,e.2⟩
          invFun:=fun e=>⟨e.1,e.2⟩
          left_inv:=fun _=>rfl
          right_inv:=fun _=>rfl }
      have hcard : Fintype.card (ForestLinkSub C)=C.card :=
        (Fintype.card_congr hEc).trans (Fintype.card_coe C)
      rw [hcard]
      exact card_rainbowClass hL c
    rw [← hc,← Finset.card_univ,← Finset.prod_const]
    unfold G
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun e _ => ?_
    have hr0 := su2StapleScale_nonneg (forestChordEmbed C v) e.1
    have hr6 := su2StapleScale_le_six (forestChordEmbed C v) e.1
    apply (omega4_gt_rainbow_constant _).le
    change |y*su2StapleScale (forestChordEmbed C v) e.1| ≤ 18/5
    rw [abs_mul,abs_of_nonneg hr0]
    calc _ ≤ (3/5)*6 := mul_le_mul hy hr6 hr0 (by norm_num)
         _ = _ := by norm_num
  have hGint : Integrable G (chordHaar 2 C) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcint : Integrable (fun _ : ChordLinkSub C → SUN 2 =>
    (529/10000 : ℝ)^(Fintype.card (Site4D L))) (chordHaar 2 C) := integrable_const _
  have hi := integral_mono hcint hGint hg
  simp only [integral_const,probReal_univ,one_smul] at hi
  exact ⟨rfl,hi,(pow_pos (by norm_num : (0:ℝ)<529/10000) _).trans_le hi⟩

end
end TruthMines.Results.YangMills4DMassGap.RainbowBessel
