/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CuspidalModel
import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm.BlockQuotient
import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.PatternProduct
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WhittakerUnfolding
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StageMeasure
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ColumnBessel
public import TruthMines.Core.MeasureTheory.NormalizedLatticeWeilQuotient

/-! # Exact compact-radical Parseval descent of the genuine global pair, with diagonal convergence. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set NumberField _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open scoped Classical ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]
local notation "G" => normOneGL n K

/-- The actual rational stage acts trivially on its partial period.
The radical component has rational character one, and the true
leading mirabolic component preserves the same period. -/
theorem columnWhittakerPeriod_stage_invariant (h : r+1≤n)
    {φ : AdelicGL n K→ℂ} (hφ : IsLeftRationalGLInvariant φ)
    (j : rationalWhittakerNormOne (K:=K) h) (g : G) :
    columnWhittakerPeriod (r+1) φ (j.val*g).val =
      columnWhittakerPeriod (r+1) φ g.val := by
  obtain ⟨a,ha,hj⟩ := j.property
  obtain ⟨u,p,hap⟩ := ha
  let U := PatternUnipotent.embedRational (afterColumns n (r+1)) K u
  have hU : afterColumnsPhase n (r+1) K U=1 :=
    radicalGenericCharacter_rational _ _ U ⟨u,rfl⟩
  rw [←hj,hap,map_mul]
  change columnWhittakerPeriod (r+1) φ
    ((U.val*rationalGL n K (leadingBlockGL h p.val))*g.val)=_
  rw [mul_assoc,columnWhittakerPeriod_left_radical (r+1) hφ U,hU,Units.val_one,one_mul,
    columnWhittakerPeriod_left_leading_mirabolic r h p hφ]

theorem mem_mirabolic_radicalNormOne (r : ℕ)
    (u : (radicalNormOne (K:=K) (afterColumns n r)).range) :
    u.val.val ∈ mirabolicSubgroup n (Adele K) := by
  have hu := (mem_radicalNormOne_range (afterColumns n r) u.val).mp u.property
  exact N_le_mirabolicSubgroup n (Adele K) (afterColumns_le_full r (Adele K) hu)

theorem mem_mirabolic_rationalWhittakerNormOne (h : r≤n)
    (j : rationalWhittakerNormOne (K:=K) h) :
    j.val.val∈mirabolicSubgroup n (Adele K) := by
  obtain ⟨a,ha,hj⟩ := j.property
  obtain ⟨u,p,hap⟩ := ha
  rw [←hj,hap,map_mul]
  change rationalGL n K u.val * rationalGL n K (leadingBlockGL h p.val) ∈ _
  apply Subgroup.mul_mem
  · exact N_le_mirabolicSubgroup n (Adele K)
      (afterColumns_le_full r (Adele K) (PatternUnipotent.embedRational
        (afterColumns n r) K u).property)
  · change Gn.map (algebraMap K (Adele K)) (leadingBlockGL h p.val)∈_
    rw [←leadingBlockGL_map]
    let pA : mirabolicSubgroup r (Adele K) :=
      ⟨Gn.map (algebraMap K (Adele K)) p.val,by
        intro i hi j
        change algebraMap K (Adele K) (p.val i j) =
          (1 : Matrix (Fin r) (Fin r) (Adele K)) i j
        rw [p.property hi j]
        by_cases he : i=j <;> simp [Matrix.one_apply,he]⟩
    exact leadingBlockGL_mem_mirabolic h pA

/-- The exact weighted pair at the r-th actual partial Whittaker period. -/
def whittakerPairStage (r : ℕ) (φ ψ : AdelicGL n K→ℂ) (w : G→ℂ) (g : G) : ℂ :=
  (columnWhittakerPeriod r φ g.val*starRingEnd ℂ (columnWhittakerPeriod r ψ g.val))*w g

theorem continuous_whittakerPairStage (r : ℕ) {φ ψ : AdelicGL n K→ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) {w : G→ℂ} (hw : Continuous w) :
    Continuous (whittakerPairStage r φ ψ w) :=
  (((continuous_columnWhittakerPeriod r hφ).comp continuous_subtype_val).mul
    (continuous_star.comp ((continuous_columnWhittakerPeriod r hψ).comp continuous_subtype_val))).mul hw

theorem whittakerPairStage_radical_invariant (r : ℕ)
    {φ ψ : AdelicGL n K→ℂ} (hφ : IsLeftRationalGLInvariant φ)
    (hψ : IsLeftRationalGLInvariant ψ) {w : G→ℂ}
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (u : (radicalNormOne (K:=K) (afterColumns n r)).range) (g : G) :
    whittakerPairStage r φ ψ w (u.val*g)=whittakerPairStage r φ ψ w g := by
  obtain ⟨v,rfl⟩ := (radicalNormOneEquiv (afterColumns n r)).surjective u
  unfold whittakerPairStage
  rw [hw _ (mem_mirabolic_radicalNormOne r _) g]
  change (columnWhittakerPeriod r φ (v.val*g.val)*
    starRingEnd ℂ (columnWhittakerPeriod r ψ (v.val*g.val)))*w g=_
  rw [columnWhittakerPair_left_radical r hφ hψ]

theorem whittakerPairStage_rational_invariant (h : r+1≤n)
    {φ ψ : AdelicGL n K→ℂ} (hφ : IsLeftRationalGLInvariant φ)
    (hψ : IsLeftRationalGLInvariant ψ) {w : G→ℂ}
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (j : rationalWhittakerNormOne (K:=K) h) (g : G) :
    whittakerPairStage (r+1) φ ψ w (j.val*g)=whittakerPairStage (r+1) φ ψ w g := by
  unfold whittakerPairStage
  rw [columnWhittakerPeriod_stage_invariant h hφ j g,
    columnWhittakerPeriod_stage_invariant h hψ j g,
    hw _ (mem_mirabolic_rationalWhittakerNormOne h j) g]


/-- The rational column mover is the true leading block, using the
canonical composition theorem. -/
theorem columnRationalMover_eq_leadingNormOne (h : r<n) (a : Gn r K) :
    columnRationalMover h a=(rationalLeadingNormOne (Nat.le_of_lt h) a).val := by
  simp only [columnRationalMover,rationalLeadingNormOne,mirabolicLevi_val_eq_leadingBlock,
    leadingBlockGL_trans]
  rfl

theorem rationalLeadingNormOne_mem_mirabolic (h : r<n) (a : Gn r K) :
    (rationalLeadingNormOne (Nat.le_of_lt h) a).val∈mirabolicSubgroup n (Adele K) := by
  rw [←columnRationalMover_eq_leadingNormOne h a]
  exact columnRationalMover_mem_mirabolic h a

/-- Exact mixed compact-radical averaging, before removing the zero
frequency: actual split-radical Fubini and covariance alone. -/
theorem whittakerPairStage_average_column (h : r+1<n)
    {φ ψ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (g : G) :
    (∫ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        whittakerPairStage (r+2) φ ψ w (u.val*g)
        ∂radicalNormOneHaar (afterColumns n (r+1))) =
      (∫ y in PatternUnipotent.fundamentalDomain (singleColumn n (r+1)) K,
          columnWhittakerPeriod (r+2) φ (y.val*g.val)*
            starRingEnd ℂ (columnWhittakerPeriod (r+2) ψ (y.val*g.val))
            ∂PatternUnipotent.adelicHaar (singleColumn n (r+1)) K)*w g := by
  let p:=afterColumns n (r+1)
  let a:=afterColumns n (r+2)
  let b:=singleColumn n (r+1)
  let s:=afterColumns_singleColumn_split n (r+1)
  let e:=radicalNormOneEquiv (K:=K) p
  let F:=whittakerPairStage (r+2) φ ψ w
  let f:=fun u : p.grp (Adele K)=>F (radicalNormOne p u*g)
  have hf : Continuous f := (continuous_whittakerPairStage (r+2) hφc hψc hwc).comp
    ((continuous_radicalNormOne p).mul continuous_const)
  have hfr (z : PatternUnipotent.rationalSubgroup p K) (u : p.grp (Adele K)) :
      f (z.val*u)=f u := by
    obtain ⟨v,hv⟩:=z.property
    have hz : radicalNormOne p z.val ∈ rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h) := by
      rw [rationalWhittakerNormOne_step h,←hv,radicalNormOne_rational]
      exact ⟨v.val,afterColumns_le_tailLeviSubgroup (Nat.le_of_lt h) ⊤ v.property,rfl⟩
    dsimp only [f]
    rw [map_mul,mul_assoc]
    exact whittakerPairStage_rational_invariant (Nat.succ_le_of_lt h)
      hφ hψ hw ⟨_,hz⟩ _
  have he : MeasurePreserving e (PatternUnipotent.adelicHaar p K) (radicalNormOneHaar p) :=
    ⟨e.continuous.measurable,rfl⟩
  have hm := he.restrict_image_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (PatternUnipotent.fundamentalDomain p K)
  have havg : (∫ u in radicalNormOneDomain p,F (u.val*g) ∂radicalNormOneHaar p)=
      ∫ u in PatternUnipotent.fundamentalDomain p K,f u ∂PatternUnipotent.adelicHaar p K :=
    (hm.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun u : (radicalNormOne p).range=>F (u.val*g))).symm
  rw [havg,s.setIntegral_fundamentalDomain f hf hfr]
  have hinner (y : b.grp (Adele K)) (x : a.grp (Adele K)) :
      f (s.blockHomeomorph (K:=K) (x,y))=F (radicalNormOne b y*g) := by
    have hval : radicalNormOne p (s.blockHomeomorph (K:=K) (x,y))=
        radicalNormOne a x*radicalNormOne b y := by
      apply Subtype.ext
      exact s.blockHomeomorph_val x y
    rw [show f (s.blockHomeomorph (K:=K) (x,y))=
      F (radicalNormOne p (s.blockHomeomorph (K:=K) (x,y))*g) from rfl,hval,mul_assoc]
    exact whittakerPairStage_radical_invariant (r+2) hφ hψ hw
      ⟨radicalNormOne a x,⟨x,rfl⟩⟩ _
  have hone (z : ℂ) : (∫ _ in PatternUnipotent.fundamentalDomain a K,z
      ∂PatternUnipotent.adelicHaar a K)=z := by
    rw [setIntegral_const]
    have hm : (PatternUnipotent.adelicHaar a K).real
        (PatternUnipotent.fundamentalDomain a K)=1 := by
      rw [measureReal_def,PatternUnipotent.adelicHaar_fundamentalDomain_eq_one a
        (PatternUnipotent.isFundamentalDomain_fundamentalDomain a K),ENNReal.toReal_one]
    rw [hm,one_smul]
  simp_rw [hinner]
  change (∫ y in PatternUnipotent.fundamentalDomain b K,
      ∫ _ in PatternUnipotent.fundamentalDomain a K,F (radicalNormOne b y*g)
        ∂PatternUnipotent.adelicHaar a K ∂PatternUnipotent.adelicHaar b K)=_
  have heq : (∫ y in PatternUnipotent.fundamentalDomain b K,
      ∫ _ in PatternUnipotent.fundamentalDomain a K,F (radicalNormOne b y*g)
        ∂PatternUnipotent.adelicHaar a K ∂PatternUnipotent.adelicHaar b K)=
      ∫ y in PatternUnipotent.fundamentalDomain b K,F (radicalNormOne b y*g)
        ∂PatternUnipotent.adelicHaar b K := by
    apply integral_congr_ae
    filter_upwards [] with y
    exact hone _
  rw [heq]
  have hy (y : b.grp (Adele K)) : (radicalNormOne b y).val∈mirabolicSubgroup n (Adele K) :=
    N_le_mirabolicSubgroup n (Adele K) (singleColumn_le_full n (r+1) (Adele K) y.property)
  have hweight (y : b.grp (Adele K)) : w (radicalNormOne b y*g)=w g :=
    hw _ (hy y) g
  change (∫ y in PatternUnipotent.fundamentalDomain b K,
    (columnWhittakerPeriod (r+2) φ (y.val*g.val)*
      starRingEnd ℂ (columnWhittakerPeriod (r+2) ψ (y.val*g.val)))*
      w (radicalNormOne b y*g) ∂PatternUnipotent.adelicHaar b K)=_
  simp_rw [hweight]
  rw [integral_mul_const]

/-- Exact mixed compact-radical averaging at one step. The integral is
over the actual normalized subgroup of norm-one GL; the sum is over
true rational mirabolic coset representatives. -/
theorem whittakerPairStage_average_split (h : r+1<n)
    {φ ψ : AdelicGL n K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (g : G) :
    (∫ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        whittakerPairStage (r+2) φ ψ w (u.val*g)
        ∂radicalNormOneHaar (afterColumns n (r+1))) =
      ∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
        whittakerPairStage (r+1) φ ψ w
          (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g) := by
  rw [whittakerPairStage_average_column h hφ.continuous hφ.left_invariant hψc hψ hwc hw g,
    (columnWhittakerPeriod_mirabolic_parseval_group h hφ hψc hψ g.val).2,
    ←tsum_mul_right]
  apply tsum_congr
  intro c
  dsimp only
  rw [columnRationalMover_eq_leadingNormOne h]
  change _ = (columnWhittakerPeriod (r+1) φ _*
      starRingEnd ℂ (columnWhittakerPeriod (r+1) ψ _))*
      w (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g)
  rw [hw _ (rationalLeadingNormOne_mem_mirabolic h c.out⁻¹) g]
  rfl

/-- The genuine nonnegative diagonal majorant, using the magnitude of
the original row weight rather than an asserted Schwartz property for
its absolute value. -/
def whittakerPairStageDiagonalReal (r : ℕ) (φ : AdelicGL n K→ℂ)
    (w : G→ℂ) (g : G) : ℝ :=
  ‖columnWhittakerPeriod r φ g.val‖^2*‖w g‖

def whittakerPairStageDiagonal (r : ℕ) (φ : AdelicGL n K→ℂ)
    (w : G→ℂ) (g : G) : ℝ≥0∞ :=
  ENNReal.ofReal (whittakerPairStageDiagonalReal r φ w g)

theorem whittakerPairStageDiagonalReal_nonneg (r : ℕ) (φ : AdelicGL n K→ℂ)
    (w : G→ℂ) (g : G) : 0≤whittakerPairStageDiagonalReal r φ w g := by
  unfold whittakerPairStageDiagonalReal
  positivity

theorem continuous_whittakerPairStageDiagonalReal (r : ℕ) {φ : AdelicGL n K→ℂ}
    (hφ : Continuous φ) {w : G→ℂ} (hw : Continuous w) :
    Continuous (whittakerPairStageDiagonalReal r φ w) :=
  (((continuous_columnWhittakerPeriod r hφ).comp continuous_subtype_val).norm.pow 2).mul hw.norm

theorem whittakerPairStage_diag_cast (r : ℕ) (φ : AdelicGL n K→ℂ) (w : G→ℂ) (g : G) :
    whittakerPairStage r φ φ (fun x=>(‖w x‖:ℂ)) g=
      (whittakerPairStageDiagonalReal r φ w g:ℂ) := by
  unfold whittakerPairStage whittakerPairStageDiagonalReal
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

theorem whittakerPairStage_diag_enorm (r : ℕ) (φ : AdelicGL n K→ℂ) (w : G→ℂ) (g : G) :
    ‖whittakerPairStage r φ φ w g‖ₑ=whittakerPairStageDiagonal r φ w g := by
  rw [←ofReal_norm]
  unfold whittakerPairStage whittakerPairStageDiagonal whittakerPairStageDiagonalReal
  simp [pow_two]

theorem whittakerPairStageDiagonal_average_split (h : r+1<n)
    {φ : AdelicGL n K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (g : G) :
    (∫⁻ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        whittakerPairStageDiagonal (r+2) φ w (u.val*g)
        ∂radicalNormOneHaar (afterColumns n (r+1))) =
      ∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
        whittakerPairStageDiagonal (r+1) φ w
          (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g) := by
  let p:=afterColumns n (r+1)
  let U:=(radicalNormOne (K:=K) p).range
  let e:=radicalNormOneEquiv (K:=K) p
  let z (u : U):=whittakerPairStageDiagonalReal (r+2) φ w (u.val*g)
  let Q:=Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K
  let t (c : Q):=whittakerPairStageDiagonalReal (r+1) φ w
      (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g)
  have hAvg := whittakerPairStage_average_split (w:=fun x=>(‖w x‖:ℂ))
    h hφ hφ.continuous hφ.left_invariant
    (Complex.continuous_ofReal.comp hwc.norm) (fun u hu x=>by rw [hw u hu x]) g
  simp_rw [whittakerPairStage_diag_cast] at hAvg
  change (∫ u in radicalNormOneDomain p,(z u:ℂ) ∂radicalNormOneHaar p)=
    ∑' c : Q,(t c:ℂ) at hAvg
  obtain ⟨D,hD,hDC⟩:=PatternUnipotent.fundamentalDomain_subset_compact (K:=K) p
  have hCD : IsCompact (e '' D) := hD.image e.continuous
  have hsub : radicalNormOneDomain p⊆e '' D := Set.image_mono hDC
  have hz : Continuous z :=
    (continuous_whittakerPairStageDiagonalReal (r+2) hφ.continuous hwc).comp
      (continuous_subtype_val.mul continuous_const)
  have hzInt : IntegrableOn z (radicalNormOneDomain p) (radicalNormOneHaar p) :=
    (hz.continuousOn.integrableOn_compact hCD).mono_set hsub
  have hwrep (c : Q) : w (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g)=w g :=
    hw _ (rationalLeadingNormOne_mem_mirabolic h c.out⁻¹) g
  have htSum : Summable t := by
    have hs := (columnWhittakerPeriod_mirabolic_parseval_group h hφ hφ.continuous
      hφ.left_invariant g.val).1
    apply (hs.mul_right ‖w g‖).congr
    intro c
    dsimp only [t,whittakerPairStageDiagonalReal]
    rw [hwrep,columnRationalMover_eq_leadingNormOne h,pow_two]
    rfl
  have hReal : (∫ u in radicalNormOneDomain p,z u ∂radicalNormOneHaar p)=∑' c : Q,t c := by
    apply Complex.ofReal_injective
    calc
      _ = ∫ u in radicalNormOneDomain p,(z u:ℂ) ∂radicalNormOneHaar p :=
        integral_complex_ofReal.symm
      _ = ∑' c : Q,(t c:ℂ) := hAvg
      _ = _ := (Complex.ofReal_tsum t).symm
  change (∫⁻ u in radicalNormOneDomain p,ENNReal.ofReal (z u) ∂radicalNormOneHaar p)=
    ∑' c : Q,ENNReal.ofReal (t c)
  rw [←ofReal_integral_eq_lintegral_ofReal hzInt
    (.of_forall (fun _=>whittakerPairStageDiagonalReal_nonneg _ _ _ _)),
    hReal,ENNReal.ofReal_tsum_of_nonneg (fun _=>whittakerPairStageDiagonalReal_nonneg _ _ _ _) htSum]



/-- Nonnegative compact-radical averaging before deleting the zero
frequency, valid for any continuous rationally invariant form. -/
theorem whittakerPairStageDiagonal_average_column (h : r+1<n)
    {φ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (g : G) :
    (∫⁻ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        whittakerPairStageDiagonal (r+2) φ w (u.val*g)
        ∂radicalNormOneHaar (afterColumns n (r+1))) =
      (∫⁻ y in PatternUnipotent.fundamentalDomain (singleColumn n (r+1)) K,
        ‖columnWhittakerPeriod (r+2) φ (y.val*g.val)‖ₑ^2
        ∂PatternUnipotent.adelicHaar (singleColumn n (r+1)) K)*‖w g‖ₑ := by
  let p:=afterColumns n (r+1)
  let b:=singleColumn n (r+1)
  let U:=(radicalNormOne (K:=K) p).range
  let e:=radicalNormOneEquiv (K:=K) p
  let zU (u : U):=whittakerPairStageDiagonalReal (r+2) φ w (u.val*g)
  let zB (y : b.grp (Adele K)):=‖columnWhittakerPeriod (r+2) φ (y.val*g.val)‖^2
  have hAvg := whittakerPairStage_average_column (w:=fun x=>(‖w x‖:ℂ))
    h hφc hφ hφc hφ
    (Complex.continuous_ofReal.comp hwc.norm) (fun u hu x=>by rw [hw u hu x]) g
  simp_rw [whittakerPairStage_diag_cast,Complex.mul_conj,Complex.normSq_eq_norm_sq] at hAvg
  change (∫ u in radicalNormOneDomain p,(zU u:ℂ) ∂radicalNormOneHaar p)=
    (∫ y in PatternUnipotent.fundamentalDomain b K,(zB y:ℂ)
      ∂PatternUnipotent.adelicHaar b K)*(‖w g‖:ℂ) at hAvg
  have hReal : (∫ u in radicalNormOneDomain p,zU u ∂radicalNormOneHaar p)=
      (∫ y in PatternUnipotent.fundamentalDomain b K,zB y
        ∂PatternUnipotent.adelicHaar b K)*‖w g‖ := by
    apply Complex.ofReal_injective
    calc
      _ = ∫ u in radicalNormOneDomain p,(zU u:ℂ) ∂radicalNormOneHaar p :=
        integral_complex_ofReal.symm
      _ = (∫ y in PatternUnipotent.fundamentalDomain b K,(zB y:ℂ)
        ∂PatternUnipotent.adelicHaar b K)*(‖w g‖:ℂ) := hAvg
      _ = _ := by rw [integral_complex_ofReal,Complex.ofReal_mul]
  obtain ⟨D,hD,hDC⟩:=PatternUnipotent.fundamentalDomain_subset_compact (K:=K) p
  obtain ⟨E,hE,hEC⟩:=PatternUnipotent.fundamentalDomain_subset_compact (K:=K) b
  have hUcont : Continuous zU :=
    (continuous_whittakerPairStageDiagonalReal (r+2) hφc hwc).comp
      (continuous_subtype_val.mul continuous_const)
  have hBcont : Continuous zB :=
    ((continuous_columnWhittakerPeriod (r+2) hφc).comp
      (continuous_subtype_val.mul continuous_const)).norm.pow 2
  have hUInt : IntegrableOn zU (radicalNormOneDomain p) (radicalNormOneHaar p) :=
    (hUcont.continuousOn.integrableOn_compact (hD.image e.continuous)).mono_set (Set.image_mono hDC)
  have hBInt : IntegrableOn zB (PatternUnipotent.fundamentalDomain b K)
      (PatternUnipotent.adelicHaar b K) :=
    (hBcont.continuousOn.integrableOn_compact hE).mono_set hEC
  change (∫⁻ u in radicalNormOneDomain p,ENNReal.ofReal (zU u) ∂radicalNormOneHaar p)=_
  rw [←ofReal_integral_eq_lintegral_ofReal hUInt
    (.of_forall fun _=>whittakerPairStageDiagonalReal_nonneg _ _ _ _),hReal,
    ENNReal.ofReal_mul (integral_nonneg (fun _=>sq_nonneg _)),ofReal_norm,
    ofReal_integral_eq_lintegral_ofReal hBInt (.of_forall fun _=>sq_nonneg _)]
  simp_rw [zB,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rfl

/-- The zero coefficient may remain for a noncuspidal second form.
Discarding its nonnegative square gives the needed unconditional
Bessel bound, without changing the desired mixed unfolding theorem. -/
theorem whittakerPairStageDiagonal_average_bessel (h : r+1<n)
    {φ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (g : G) :
    (∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
        whittakerPairStageDiagonal (r+1) φ w
          (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g)) ≤
      ∫⁻ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        whittakerPairStageDiagonal (r+2) φ w (u.val*g)
          ∂radicalNormOneHaar (afterColumns n (r+1)) := by
  have he (c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K) :
      whittakerPairStageDiagonal (r+1) φ w
          (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g)=
        ‖columnWhittakerPeriod (r+1) φ (columnRationalMover h c.out⁻¹*g.val)‖ₑ^2*‖w g‖ₑ := by
    unfold whittakerPairStageDiagonal whittakerPairStageDiagonalReal
    rw [hw _ (rationalLeadingNormOne_mem_mirabolic h c.out⁻¹) g,
      columnRationalMover_eq_leadingNormOne h,ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ofReal_norm]
    rfl
  simp_rw [he]
  rw [ENNReal.tsum_mul_right,whittakerPairStageDiagonal_average_column h hφc hφ hwc hw]
  exact mul_le_mul_left (columnWhittakerPeriod_mirabolic_bessel_group h hφc hφ g.val) _

/-- A mixed pair is controlled by the two genuine diagonal majorants. -/
theorem whittakerPairStage_enorm_le_diagonal (r : ℕ) (φ ψ : AdelicGL n K→ℂ)
    (w : G→ℂ) (g : G) :
    ‖whittakerPairStage r φ ψ w g‖ₑ≤
      whittakerPairStageDiagonal r φ w g+whittakerPairStageDiagonal r ψ w g := by
  let a:=‖columnWhittakerPeriod r φ g.val‖
  let b:=‖columnWhittakerPeriod r ψ g.val‖
  let c:=‖w g‖
  have ha : 0≤a:=norm_nonneg _
  have hb : 0≤b:=norm_nonneg _
  have hc : 0≤c:=norm_nonneg _
  have hab : a*b≤a^2+b^2 := by nlinarith [sq_nonneg (a-b),mul_nonneg ha hb]
  have htot := mul_le_mul_of_nonneg_right hab hc
  unfold whittakerPairStageDiagonal whittakerPairStageDiagonalReal
  rw [←ofReal_norm,←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [whittakerPairStage,norm_mul,Complex.norm_conj]
  change a*b*c≤a^2*c+b^2*c
  rw [←add_mul]
  exact htot

section ParameterFamily
set_option maxHeartbeats 900000

theorem continuous_columnWhittakerPeriod_family {X : Type*} [TopologicalSpace X]
    (r : ℕ) {φ : X→AdelicGL n K→ℂ}
    (hφ : Continuous (Function.uncurry φ)) :
    Continuous (fun p : X×AdelicGL n K=>columnWhittakerPeriod r (φ p.1) p.2) := by
  let p:=afterColumns n r
  obtain ⟨C,hC,hDC⟩:=PatternUnipotent.fundamentalDomain_subset_compact (K:=K) p
  have hD:=PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)
  have hDreal : (PatternUnipotent.adelicHaar p K).real (PatternUnipotent.fundamentalDomain p K)=1 := by
    rw [measureReal_def,hD,ENNReal.toReal_one]
  exact continuous_setIntegral_of_compact_superset
    (PatternUnipotent.measurableSet_fundamentalDomain p K)
    (hD.trans_lt ENNReal.one_lt_top) hDreal hC hDC
    ((hφ.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))).mul
      ((Units.continuous_val.comp (continuous_radicalGenericCharacter p _).inv).comp continuous_fst))

variable {X : Type*} [TopologicalSpace X]
variable (j : normOneGL n K→X)
variable (φ ψ : X→AdelicGL n K→ℂ)
variable (w : normOneGL n K→ℂ)
local notation "pair" => fun r g=>whittakerPairStage r (φ (j g)) (ψ (j g)) w g
local notation "diag" => fun φ r g=>whittakerPairStageDiagonal r (φ (j g)) w g

variable (hj : Continuous j)
variable (hjI : ∀ u : normOneGL n K,u.val∈mirabolicSubgroup n (Adele K)→∀ g,j (u*g)=j g)
variable (hφc : Continuous (Function.uncurry φ)) (hψc : Continuous (Function.uncurry ψ))
variable (hφ : ∀ x,IsCuspidalAutomorphicFunction (φ x))
variable (hφI : ∀ x,IsLeftRationalGLInvariant (φ x))
variable (hψI : ∀ x,IsLeftRationalGLInvariant (ψ x))
variable (hwc : Continuous w)
variable (hw : ∀ u : normOneGL n K,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)

include hj hφc hψc hwc in
theorem continuous_whittakerFamilyPair (r : ℕ) : Continuous (pair r) :=
  ((((continuous_columnWhittakerPeriod_family r hφc).comp (hj.prodMk continuous_subtype_val)).mul
    (continuous_star.comp ((continuous_columnWhittakerPeriod_family r hψc).comp
      (hj.prodMk continuous_subtype_val)))).mul hwc)

include hj hφc hwc in
theorem measurable_whittakerFamilyDiag (r : ℕ) : Measurable (diag φ r) :=
  ((((continuous_columnWhittakerPeriod_family r hφc).comp
    (hj.prodMk continuous_subtype_val)).norm.pow 2).mul hwc.norm).measurable.ennreal_ofReal

include hjI hφI hψI hw in
private theorem familyPair_rational_invariant (h : r+1≤n)
    (u : rationalWhittakerNormOne (K:=K) h) (g : G) :
    pair (r+1) (u.val*g)=pair (r+1) g := by
  dsimp only
  rw [hjI _ (mem_mirabolic_rationalWhittakerNormOne h u) g]
  exact whittakerPairStage_rational_invariant h (hφI (j g))
    (hψI (j g)) hw u g

include hjI hφI hw in
private theorem familyDiag_rational_invariant (h : r+1≤n)
    (u : rationalWhittakerNormOne (K:=K) h) (g : G) :
    diag φ (r+1) (u.val*g)=diag φ (r+1) g := by
  simp only [←whittakerPairStage_diag_enorm]
  exact congrArg (fun z : ℂ=>‖z‖ₑ) (familyPair_rational_invariant j φ φ w hjI hφI hφI hw h u g)

include hjI hφ hψc hψI hwc hw in
private theorem familyPair_average_split (h : r+1<n) (g : G) :
    (∫ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        pair (r+2) (u.val*g) ∂radicalNormOneHaar (afterColumns n (r+1))) =
      ∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
        pair (r+1) (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g) := by
  have hψg : Continuous (ψ (j g)) := hψc.comp (continuous_const.prodMk continuous_id)
  simpa only [hjI _ (mem_mirabolic_radicalNormOne (r+1) _) _,
    hjI _ (rationalLeadingNormOne_mem_mirabolic h _) _] using
    whittakerPairStage_average_split h (hφ (j g)) hψg (hψI (j g)) hwc hw g

include hjI hφ hwc hw in
private theorem familyDiag_average_split (h : r+1<n) (g : G) :
    (∫⁻ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        diag φ (r+2) (u.val*g) ∂radicalNormOneHaar (afterColumns n (r+1))) =
      ∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
        diag φ (r+1) (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g) := by
  simpa only [hjI _ (mem_mirabolic_radicalNormOne (r+1) _) _,
    hjI _ (rationalLeadingNormOne_mem_mirabolic h _) _] using
    whittakerPairStageDiagonal_average_split h (hφ (j g)) hwc hw g

include hj hjI hφc hφ hwc hw in
private theorem familyDiag_step (h : r+1<n) (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt h)),
        diag φ (r+1) g ∂μ)=
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        diag φ (r+2) g ∂μ := by
  let h₁:=Nat.le_of_lt h
  let h₂:=Nat.succ_le_of_lt h
  let F₁:=diag φ (r+1)
  let F₂:=diag φ (r+2)
  have hF₁ : Measurable F₁ := measurable_whittakerFamilyDiag j φ w hj hφc hwc _
  have hF₂ : Measurable F₂ := measurable_whittakerFamilyDiag j φ w hj hφc hwc _
  have hInv₁ (u : rationalWhittakerNormOne (K:=K) h₁) g : F₁ (u.val*g)=F₁ g :=
    familyDiag_rational_invariant j φ w hjI (fun x=>(hφ x).left_invariant) hw h₁ u g
  have hInv₂ (u : tailLeviNormOneTop (K:=K) h₁) g : F₂ (u.val*g)=F₂ g := by
    let u' : rationalWhittakerNormOne (K:=K) h₂ :=
      ⟨u.val,(rationalWhittakerNormOne_step (K:=K) h).symm ▸ u.property⟩
    exact familyDiag_rational_invariant j φ w hjI (fun x=>(hφ x).left_invariant) hw h₂ u' g
  calc
    _ = ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),
        ∑' q : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
          F₁ (rationalLeadingNormOne h₁ q.out⁻¹*g) ∂μ :=
      stageRelative_lintegral h₁ μ F₁ hF₁ hInv₁
    _ = ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),
        ∫⁻ u in radicalNormOneDomain (afterColumns n (r+1)),F₂ (u.val*g)
          ∂radicalNormOneHaar (afterColumns n (r+1)) ∂μ := by
      exact lintegral_congr fun g=>(familyDiag_average_split j φ w hjI hφ hwc hw h g).symm
    _ = ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),F₂ g ∂μ :=
      stageNormalizedAverage_lintegral h₁ μ F₂ hF₂ hInv₂
    _ = _ := by rw [←exactDomain_congr (rationalWhittakerNormOne_step (K:=K) h)]

include hjI hφc hφI hwc hw in
private theorem familyDiag_average_bessel (h : r+1<n) (g : G) :
    (∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
      diag φ (r+1) (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g)) ≤
      ∫⁻ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        diag φ (r+2) (u.val*g) ∂radicalNormOneHaar (afterColumns n (r+1)) := by
  have hφg : Continuous (φ (j g)) := hφc.comp (continuous_const.prodMk continuous_id)
  simpa only [hjI _ (mem_mirabolic_radicalNormOne (r+1) _) _,
    hjI _ (rationalLeadingNormOne_mem_mirabolic h _) _] using
    whittakerPairStageDiagonal_average_bessel h hφg (hφI (j g)) hwc hw g

include hj hjI hφc hφI hwc hw in
private theorem familyDiag_step_le (h : r+1<n) (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt h)),
        diag φ (r+1) g ∂μ)≤
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        diag φ (r+2) g ∂μ := by
  let h₁:=Nat.le_of_lt h
  let h₂:=Nat.succ_le_of_lt h
  let F₁:=diag φ (r+1)
  let F₂:=diag φ (r+2)
  have hF₁ : Measurable F₁ := measurable_whittakerFamilyDiag j φ w hj hφc hwc _
  have hF₂ : Measurable F₂ := measurable_whittakerFamilyDiag j φ w hj hφc hwc _
  have hInv₁ (u : rationalWhittakerNormOne (K:=K) h₁) g : F₁ (u.val*g)=F₁ g :=
    familyDiag_rational_invariant j φ w hjI hφI hw h₁ u g
  have hInv₂ (u : tailLeviNormOneTop (K:=K) h₁) g : F₂ (u.val*g)=F₂ g := by
    let u' : rationalWhittakerNormOne (K:=K) h₂ :=
      ⟨u.val,(rationalWhittakerNormOne_step (K:=K) h).symm ▸ u.property⟩
    exact familyDiag_rational_invariant j φ w hjI hφI hw h₂ u' g
  calc
    _ = ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),
        ∑' q : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
          F₁ (rationalLeadingNormOne h₁ q.out⁻¹*g) ∂μ :=
      stageRelative_lintegral h₁ μ F₁ hF₁ hInv₁
    _ ≤ ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),
        ∫⁻ u in radicalNormOneDomain (afterColumns n (r+1)),F₂ (u.val*g)
          ∂radicalNormOneHaar (afterColumns n (r+1)) ∂μ := by
      exact lintegral_mono fun g=>familyDiag_average_bessel j φ w hjI hφc hφI hwc hw h g
    _ = ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),F₂ g ∂μ :=
      stageNormalizedAverage_lintegral h₁ μ F₂ hF₂ hInv₂
    _ = _ := by rw [←exactDomain_congr (rationalWhittakerNormOne_step (K:=K) h)]

include hj hφc hψc hwc in
private theorem familyPair_integrable_of_diags (r : ℕ) (μ : Measure G) (D : Set G)
    (hD₁ : (∫⁻ g in D,diag φ r g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in D,diag ψ r g ∂μ)<⊤) :
    IntegrableOn (pair r) D μ := by
  refine ⟨(continuous_whittakerFamilyPair j φ ψ w hj hφc hψc hwc r).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    _ ≤ ∫⁻ g in D,diag φ r g+diag ψ r g ∂μ :=
      lintegral_mono fun g=>whittakerPairStage_enorm_le_diagonal r (φ (j g)) (ψ (j g)) w g
    _ = _ + _ := lintegral_add_left (measurable_whittakerFamilyDiag j φ w hj hφc hwc r) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hD₁,hD₂⟩

include hj hjI hφc hψc hφ hψI hwc hw in
private theorem familyPair_step (h : r+1<n) (μ : Measure G) [μ.IsHaarMeasure]
    (hD₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        diag φ (r+2) g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        diag ψ (r+2) g ∂μ)<⊤) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt h)),
        pair (r+1) g ∂μ)=
      ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        pair (r+2) g ∂μ := by
  let h₁:=Nat.le_of_lt h
  let h₂:=Nat.succ_le_of_lt h
  let F₁:=pair (r+1)
  let F₂:=pair (r+2)
  have hI₁ : IntegrableOn F₁ (exactDomain (rationalWhittakerNormOne (K:=K) h₁)) μ := by
    apply familyPair_integrable_of_diags j φ ψ w hj hφc hψc hwc _ μ
    · rw [familyDiag_step j φ w hj hjI hφc hφ hwc hw h μ]; exact hD₁
    · exact lt_of_le_of_lt (familyDiag_step_le j ψ w hj hjI hψc hψI hwc hw h μ) hD₂
  have hI₂ : IntegrableOn F₂ (exactDomain (tailLeviNormOneTop (K:=K) h₁)) μ := by
    rw [←exactDomain_congr (rationalWhittakerNormOne_step (K:=K) h)]
    exact familyPair_integrable_of_diags j φ ψ w hj hφc hψc hwc _ μ _ hD₁ hD₂
  have hInv₁ (u : rationalWhittakerNormOne (K:=K) h₁) g : F₁ (u.val*g)=F₁ g :=
    familyPair_rational_invariant j φ ψ w hjI (fun x=>(hφ x).left_invariant) hψI hw h₁ u g
  have hInv₂ (u : tailLeviNormOneTop (K:=K) h₁) g : F₂ (u.val*g)=F₂ g := by
    let u' : rationalWhittakerNormOne (K:=K) h₂ :=
      ⟨u.val,(rationalWhittakerNormOne_step (K:=K) h).symm ▸ u.property⟩
    exact familyPair_rational_invariant j φ ψ w hjI (fun x=>(hφ x).left_invariant) hψI hw h₂ u' g
  have hF₁ := (continuous_whittakerFamilyPair j φ ψ w hj hφc hψc hwc (r+1)).measurable
  have hF₂ := (continuous_whittakerFamilyPair j φ ψ w hj hφc hψc hwc (r+2)).measurable
  calc
    _ = ∫ g in exactDomain (tailLeviNormOneTop h₁),
        ∑' q : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
          F₁ (rationalLeadingNormOne h₁ q.out⁻¹*g) ∂μ :=
      stageRelative_integral h₁ μ F₁ hF₁ hInv₁ hI₁
    _ = ∫ g in exactDomain (tailLeviNormOneTop h₁),
        ∫ u in radicalNormOneDomain (afterColumns n (r+1)),F₂ (u.val*g)
          ∂radicalNormOneHaar (afterColumns n (r+1)) ∂μ :=
      integral_congr_ae (.of_forall fun g=>
        (familyPair_average_split j φ ψ w hjI hψc hφ hψI hwc hw h g).symm)
    _ = ∫ g in exactDomain (tailLeviNormOneTop h₁),F₂ g ∂μ :=
      stageNormalizedAverage_integral h₁ μ F₂ hF₂ hInv₂ hI₂
    _ = _ := by rw [←exactDomain_congr (rationalWhittakerNormOne_step (K:=K) h)]

include hj hjI hφc hφ hwc hw in
theorem whittakerFamilyDiag_induction (h : r+1≤n) (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n)),
        diag φ 1 g ∂μ)=
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),diag φ (r+1) g ∂μ := by
  induction r with
  | zero=>rfl
  | succ m ih=>
    have hm : m+1<n := by omega
    exact (ih (Nat.le_of_lt hm)).trans (familyDiag_step j φ w hj hjI hφc hφ hwc hw hm μ)

include hj hjI hφc hψc hφ hψI hwc hw in
theorem whittakerFamilyPair_induction (h : r+1≤n) (μ : Measure G) [μ.IsHaarMeasure]
    (hD₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),diag φ (r+1) g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),diag ψ (r+1) g ∂μ)<⊤) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n)),
        pair 1 g ∂μ)=
      ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) h),pair (r+1) g ∂μ := by
  induction r with
  | zero=>rfl
  | succ m ih=>
    have hm : m+1<n := by omega
    have h₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt hm)),
        diag φ (m+1) g ∂μ)<⊤ := by
      rw [familyDiag_step j φ w hj hjI hφc hφ hwc hw hm μ]; exact hD₁
    have h₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt hm)),
        diag ψ (m+1) g ∂μ)<⊤ := by
      exact lt_of_le_of_lt (familyDiag_step_le j ψ w hj hjI hψc hψI hwc hw hm μ) hD₂
    exact (ih (Nat.le_of_lt hm) h₁ h₂).trans
      (familyPair_step j φ ψ w hj hjI hφc hψc hφ hψI hwc hw hm μ hD₁ hD₂)

end ParameterFamily

/-- One exact nonnegative diagonal unfolding step. The identity supplies
finite integrability at the smaller stage, not an assumed convergence
condition on its Whittaker coefficients. -/
theorem whittakerPairStageDiagonal_step (h : r+1<n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ : AdelicGL n K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt h)),
        whittakerPairStageDiagonal (r+1) φ w g ∂μ)=
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        whittakerPairStageDiagonal (r+2) φ w g ∂μ := by
  exact familyDiag_step (fun _ : G=>(():Unit)) (fun _ : Unit=>φ) w continuous_const (fun _ _ _=>rfl)
    (hφ.continuous.comp continuous_snd) (fun _=>hφ) hwc hw h μ


/-- A noncuspidal diagonal may have a zero Fourier mode; the
nonnegative Bessel bound still propagates finite integrals. -/
theorem whittakerPairStageDiagonal_step_le (h : r+1<n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt h)),
        whittakerPairStageDiagonal (r+1) φ w g ∂μ)≤
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        whittakerPairStageDiagonal (r+2) φ w g ∂μ := by
  exact familyDiag_step_le (fun _ : G=>(():Unit)) (fun _ : Unit=>φ) w continuous_const (fun _ _ _=>rfl)
    (hφc.comp continuous_snd) (fun _=>hφ) hwc hw h μ


/-- Both diagonal integrals control integrability of the full mixed
pair on an actual exact rational domain. -/
theorem integrable_whittakerPairStage_of_diagonals (r : ℕ) (μ : Measure G)
    {φ ψ : AdelicGL n K→ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {w : G→ℂ} (hwc : Continuous w) (D : Set G)
    (hD₁ : (∫⁻ g in D,whittakerPairStageDiagonal r φ w g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in D,whittakerPairStageDiagonal r ψ w g ∂μ)<⊤) :
    IntegrableOn (whittakerPairStage r φ ψ w) D μ := by
  exact familyPair_integrable_of_diags (fun _ : G=>(():Unit)) (fun _ : Unit=>φ) (fun _ : Unit=>ψ) w continuous_const
    (hφ.comp continuous_snd) (hψ.comp continuous_snd) hwc r μ D hD₁ hD₂


/-- One exact mixed unfolding step, with convergence supplied by the
two actual diagonal integrals. -/
theorem whittakerPairStage_step (h : r+1<n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ ψ : AdelicGL n K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (hD₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        whittakerPairStageDiagonal (r+2) φ w g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        whittakerPairStageDiagonal (r+2) ψ w g ∂μ)<⊤) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt h)),
        whittakerPairStage (r+1) φ ψ w g ∂μ)=
      ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        whittakerPairStage (r+2) φ ψ w g ∂μ := by
  exact familyPair_step (fun _ : G=>(():Unit)) (fun _ : Unit=>φ) (fun _ : Unit=>ψ) w continuous_const (fun _ _ _=>rfl)
    (hφ.continuous.comp continuous_snd) (hψc.comp continuous_snd)
    (fun _=>hφ) (fun _=>hψ) hwc hw h μ hD₁ hD₂


/-- Iterate the true compact-column identities from the full mirabolic
stage to the first Whittaker stage. -/
theorem whittakerPairStageDiagonal_induction (h : r+1≤n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ : AdelicGL n K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g) :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n)),
        whittakerPairStageDiagonal 1 φ w g ∂μ)=
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),
        whittakerPairStageDiagonal (r+1) φ w g ∂μ := by
  exact whittakerFamilyDiag_induction (fun _ : G=>(():Unit)) (fun _ : Unit=>φ) w continuous_const (fun _ _ _=>rfl)
    (hφ.continuous.comp continuous_snd) (fun _=>hφ) hwc hw h μ


theorem whittakerPairStage_induction (h : r+1≤n) (μ : Measure G) [μ.IsHaarMeasure]
    {φ ψ : AdelicGL n K→ℂ}
    (hφ : IsCuspidalAutomorphicFunction φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (hD₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),
        whittakerPairStageDiagonal (r+1) φ w g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),
        whittakerPairStageDiagonal (r+1) ψ w g ∂μ)<⊤) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n)),
        whittakerPairStage 1 φ ψ w g ∂μ)=
      ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) h),
        whittakerPairStage (r+1) φ ψ w g ∂μ := by
  exact whittakerFamilyPair_induction (fun _ : G=>(():Unit)) (fun _ : Unit=>φ) (fun _ : Unit=>ψ) w continuous_const (fun _ _ _=>rfl)
    (hφ.continuous.comp continuous_snd) (hψc.comp continuous_snd)
    (fun _=>hφ) (fun _=>hψ) hwc hw h μ hD₁ hD₂


theorem rationalWhittakerNormOne_one (hn : 1≤n) :
    rationalWhittakerNormOne (K:=K) hn =
      (radicalNormOneLattice (K:=K) (Pattern.full n)).map
        (radicalNormOne (K:=K) (Pattern.full n)).range.subtype := by
  unfold rationalWhittakerNormOne
  rw [rationalWhittakerStage_one hn]
  ext g
  constructor
  · rintro ⟨u,hu,rfl⟩
    let z : (Pattern.full n).grp K:=⟨u,hu⟩
    let v:=PatternUnipotent.embedRational (Pattern.full n) K z
    exact ⟨radicalNormOneEquiv (Pattern.full n) v,⟨v,⟨z,rfl⟩,rfl⟩,
      radicalNormOne_rational (Pattern.full n) z⟩
  · rintro ⟨v,⟨u,⟨z,hz⟩,hu⟩,rfl⟩
    refine ⟨z.val,z.property,?_⟩
    rw [←hu,←hz]
    exact (radicalNormOne_rational (Pattern.full n) z).symm

/-- Actual adelic maximal-unipotent quotient in norm-one GL. -/
abbrev adelicUnipotentNormOne (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Subgroup (normOneGL n K) := (radicalNormOne (K:=K) (Pattern.full n)).range

theorem whittakerPairStage_one_radical_invariant
    {φ ψ : AdelicGL n K→ℂ} (hφ : IsLeftRationalGLInvariant φ)
    (hψ : IsLeftRationalGLInvariant ψ) {w : G→ℂ}
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)
    (u : adelicUnipotentNormOne n K) (g : G) :
    whittakerPairStage 1 φ ψ w (u.val*g)=whittakerPairStage 1 φ ψ w g := by
  have he : adelicUnipotentNormOne n K=(radicalNormOne (K:=K) (afterColumns n 1)).range := by
    rw [afterColumns_one]
  let v : (radicalNormOne (K:=K) (afterColumns n 1)).range := ⟨u.val,he ▸ u.property⟩
  exact whittakerPairStage_radical_invariant 1 hφ hψ hw v g

def unipotentQuotientMeasure (μ : Measure G) [μ.IsHaarMeasure] :
    Measure (G ⧸ adelicUnipotentNormOne n K) :=
  TruthMines.Core.MeasureTheory.Weil.quotientMeasureLCSC (adelicUnipotentNormOne n K)
    μ (radicalNormOneHaar (Pattern.full n)) (isClosed_radicalNormOne_range (Pattern.full n))

instance unipotentQuotientMeasure_finiteOnCompacts (μ : Measure G) [μ.IsHaarMeasure] :
    IsFiniteMeasureOnCompacts (unipotentQuotientMeasure μ) := by
  let H := adelicUnipotentNormOne n K
  have hH : IsClosed (H : Set G) := isClosed_radicalNormOne_range (Pattern.full n)
  let : IsClosed (H : Set G) := hH
  let : PolishSpace G := polish_of_lcsc_group G
  let : BorelSpace (G⧸H) := CosetSpace.borelSpace
  exact TruthMines.Core.MeasureTheory.Weil.quotientMeasureLCSC_finiteOnCompacts H μ
    (radicalNormOneHaar (Pattern.full n)) hH

instance unipotentQuotientMeasure_sigmaFinite (μ : Measure G) [μ.IsHaarMeasure] :
    SigmaFinite (unipotentQuotientMeasure μ) := by
  let H := adelicUnipotentNormOne n K
  have hH : IsClosed (H : Set G) := isClosed_radicalNormOne_range (Pattern.full n)
  let : IsClosed (H : Set G) := hH
  let : PolishSpace G := polish_of_lcsc_group G
  let : BorelSpace (G⧸H) := CosetSpace.borelSpace
  infer_instance

/-- The normalized continuous maximal-unipotent quotient measure is
literally the pushforward of the chosen exact domain for N(K). -/
theorem map_whittakerStageOne_quotient (hn : 1≤n)
    (μ : Measure G) [μ.IsHaarMeasure] :
    (μ.restrict (exactDomain (rationalWhittakerNormOne (K:=K) hn))).map
      (inverseCoset (adelicUnipotentNormOne n K))=unipotentQuotientMeasure μ := by
  let p:=Pattern.full n
  let H:=adelicUnipotentNormOne n K
  let Λ:=radicalNormOneLattice (K:=K) p
  have hUniq (g : G) : ∃! j : Λ.map H.subtype,
      j.val*g∈exactDomain (rationalWhittakerNormOne (K:=K) hn) := by
    rw [←rationalWhittakerNormOne_one hn]
    exact exactDomain_unique _ _
  exact TruthMines.Core.MeasureTheory.Weil.map_restrict_normalized_lattice_quotient
    H (isClosed_radicalNormOne_range p) Λ (radicalNormOneHaar p) μ
    (measurableSet_exactDomain _) hUniq
    (fun _ hC=>radicalNormOneLattice_fundamentalDomain p hC)


section ParameterQuotient
set_option maxHeartbeats 900000

variable {X : Type*} [TopologicalSpace X]
variable (j : normOneGL n K→X)
variable (φ ψ : X→AdelicGL n K→ℂ)
variable (w : normOneGL n K→ℂ)
local notation "pair" => fun r g=>whittakerPairStage r (φ (j g)) (ψ (j g)) w g
local notation "diag" => fun φ r g=>whittakerPairStageDiagonal r (φ (j g)) w g

variable (hj : Continuous j)
variable (hjI : ∀ u : normOneGL n K,u.val∈mirabolicSubgroup n (Adele K)→∀ g,j (u*g)=j g)
variable (hφc : Continuous (Function.uncurry φ)) (hψc : Continuous (Function.uncurry ψ))
variable (hφI : ∀ x,IsLeftRationalGLInvariant (φ x))
variable (hψI : ∀ x,IsLeftRationalGLInvariant (ψ x))
variable (hwc : Continuous w)
variable (hw : ∀ u : normOneGL n K,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)

include hjI hφI hψI hw in
private theorem familyPair_one_radical_invariant (u : adelicUnipotentNormOne n K) (g : G) :
    pair 1 (u.val*g)=pair 1 g := by
  have he : adelicUnipotentNormOne n K=(radicalNormOne (K:=K) (afterColumns n 1)).range := by
    rw [afterColumns_one]
  let v : (radicalNormOne (K:=K) (afterColumns n 1)).range := ⟨u.val,he ▸ u.property⟩
  dsimp only
  rw [hjI _ (mem_mirabolic_radicalNormOne 1 v) g]
  exact whittakerPairStage_one_radical_invariant (hφI (j g))
    (hψI (j g)) hw u g

include hj hjI hφc hψc hφI hψI hwc hw in
/-- The parameterized first stage descends through the same genuine
Weil quotient as the ordinary Whittaker pair. -/
theorem whittakerFamilyPair_one_to_adelicQuotient (hn : 1≤n)
    (μ : Measure G) [μ.IsHaarMeasure] :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),pair 1 g ∂μ)=
      ∫ q : G⧸adelicUnipotentNormOne n K,
        (globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val*
          starRingEnd ℂ (globalWhittakerCoeff (ψ (j q.out⁻¹)) q.out⁻¹.val))*w q.out⁻¹
        ∂unipotentQuotientMeasure μ := by
  let H:=adelicUnipotentNormOne n K
  let F:=pair 1
  have hF : Measurable F := (continuous_whittakerFamilyPair j φ ψ w hj hφc hψc hwc _).measurable
  have hInv (u : H) (g : G) : F (u.val*g)=F g :=
    familyPair_one_radical_invariant j φ ψ w hjI hφI hψI hw u g
  calc
    _ = ∫ q,descend H F hInv q ∂unipotentQuotientMeasure μ := by
      rw [←map_whittakerStageOne_quotient hn μ,
        integral_map (measurable_inverseCoset H).aemeasurable
          (measurable_descend H hF hInv).aestronglyMeasurable]
      simp only [descend_inverseCoset]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with q
      conv_lhs => rw [←inverseCoset_out_inv H q,descend_inverseCoset]
      simp only [F,whittakerPairStage,columnWhittakerPeriod_one]

include hj hjI hφc hψc hφI hψI hwc hw in
/-- The same exact quotient transport for the absolute mixed pair. -/
theorem lintegral_whittakerFamilyPair_eq_stageOne (hn : 1≤n)
    (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ q : G⧸adelicUnipotentNormOne n K,
        ‖(globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val*
          starRingEnd ℂ (globalWhittakerCoeff (ψ (j q.out⁻¹)) q.out⁻¹.val))*w q.out⁻¹‖ₑ
        ∂unipotentQuotientMeasure μ)=
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),‖pair 1 g‖ₑ ∂μ := by
  let H:=adelicUnipotentNormOne n K
  let F:=pair 1
  have hF : Measurable F := (continuous_whittakerFamilyPair j φ ψ w hj hφc hψc hwc _).measurable
  have hInv (u : H) (g : G) : F (u.val*g)=F g :=
    familyPair_one_radical_invariant j φ ψ w hjI hφI hψI hw u g
  let f:=descend H F hInv
  have hf : Measurable f := measurable_descend H hF hInv
  have hEq (q : G⧸H) : f q =
      (globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff (ψ (j q.out⁻¹)) q.out⁻¹.val))*w q.out⁻¹ := by
    conv_lhs => rw [←inverseCoset_out_inv H q,show f (inverseCoset H q.out⁻¹)=F q.out⁻¹ from descend_inverseCoset _ _ _ _]
    simp only [F,whittakerPairStage,columnWhittakerPeriod_one]
  calc
    _ = ∫⁻ q,‖f q‖ₑ ∂unipotentQuotientMeasure μ := by simp_rw [hEq]
    _ = _ := by
      rw [←map_whittakerStageOne_quotient hn μ,
        lintegral_map hf.enorm (measurable_inverseCoset H)]
      simp only [f,descend_inverseCoset]
      rfl

end ParameterQuotient

theorem whittakerPairStage_one_to_adelicQuotient (hn : 1≤n)
    (μ : Measure G) [μ.IsHaarMeasure]
    {φ ψ : AdelicGL n K→ℂ} (hφc : Continuous φ) (hφ : IsLeftRationalGLInvariant φ)
    (hψc : Continuous ψ) (hψ : IsLeftRationalGLInvariant ψ)
    {w : G→ℂ} (hwc : Continuous w)
    (hw : ∀ u : G,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),
      whittakerPairStage 1 φ ψ w g ∂μ)=
    ∫ q : G ⧸ adelicUnipotentNormOne n K,
      (globalWhittakerCoeff φ q.out⁻¹.val*
        starRingEnd ℂ (globalWhittakerCoeff ψ q.out⁻¹.val))*w q.out⁻¹
      ∂unipotentQuotientMeasure μ := by
  exact whittakerFamilyPair_one_to_adelicQuotient
    (fun _ : G=>(():Unit)) (fun _ : Unit=>φ) (fun _ : Unit=>ψ) w
    continuous_const (fun _ _ _=>rfl) (hφc.comp continuous_snd)
    (hψc.comp continuous_snd) (fun _=>hφ) (fun _=>hψ) hwc hw hn μ


end TruthMines.Core.NumberTheory.Automorphic.Global
end
