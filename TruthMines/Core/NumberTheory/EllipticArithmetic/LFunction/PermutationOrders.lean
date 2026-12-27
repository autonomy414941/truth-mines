module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.PermutationGlobalEuler

/-! # Central orders of actual elliptic permutation-formalism identities -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.NumberTheory.Arith.Thesis
open Filter Set Topology
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The actual meromorphic continuation, before imposing holomorphy at one. -/
def HasMeromorphicFieldLSeries {F : IntermediateField ℚ ℂ} [NumberField F]
    (h : K≤F) (W : WeierstrassCurve K) (M : ℂ → ℂ) : Prop :=
  Meromorphic M ∧ ∀ z : ℂ, (3:ℝ)/2 < z.re → M z = fieldLSeries h W z

theorem fieldContinuation_ne_top {F : IntermediateField ℚ ℂ} [NumberField F]
    {h : K≤F} {W : WeierstrassCurve K} {M : ℂ → ℂ}
    (hM : HasMeromorphicFieldLSeries h W M) (z : ℂ) :
    meromorphicOrderAt M z ≠ ⊤ := by
  letI := incAlg h
  have hopen : IsOpen {w : ℂ | (3:ℝ)/2 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : (3:ℝ)/2 < (2:ℂ).re := by norm_num
  have he : M =ᶠ[𝓝 (2:ℂ)] (W.baseChange F).LSeries := by
    filter_upwards [hopen.mem_nhds h2] with w hw
    exact hM.2 w hw
  have han : AnalyticAt ℂ M 2 := (analyticOnNhd_numberField_LSeries (W.baseChange F) 2 h2).congr he.symm
  have hne : M 2 ≠ 0 := by
    rw [hM.2 2 h2]
    exact weierstrassLSeries_ne_zero (W.baseChange F) h2
  have hord : meromorphicOrderAt M 2 = ((0:ℤ):WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff han.meromorphicAt]
    exact ⟨M,han,hne,by filter_upwards with w; simp⟩
  exact hM.1.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) (mem_univ z) (by simp [hord])

/-- Equal permutation characters give an identity of genuine central orders.
The continuations may have poles at one. All bad-prime factors have been
proved to contribute order zero. -/
theorem fieldLSeries_permutation_centralOrder
    {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (F : ι → IntermediateField ℚ ℂ) (G : κ → IntermediateField ℚ ℂ)
    [∀ i, NumberField (F i)] [∀ j, NumberField (G j)]
    (hF : ∀ i,K≤F i) (hG : ∀ j,K≤G j)
    (h : (∑ i ∈ s, ((Artin.triv qbar (GK (F i))).ind (hF i)).character) =
      ∑ j ∈ t, ((Artin.triv qbar (GK (G j))).ind (hG j)).character)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (M : ι → ℂ → ℂ) (N : κ → ℂ → ℂ)
    (hM : ∀ i ∈ s, HasMeromorphicFieldLSeries (hF i) W (M i))
    (hN : ∀ j ∈ t, HasMeromorphicFieldLSeries (hG j) W (N j)) :
    (∑ i ∈ s,meromorphicOrderAt (M i) 1) =
      ∑ j ∈ t,meromorphicOrderAt (N j) 1 := by
  obtain ⟨Q,hQm,hQa,hQ⟩ := fieldLSeries_permutation_correction_general s t F G hF hG h W
  let A : ℂ → ℂ := ∏ i ∈ s,M i
  let B : ℂ → ℂ := ∏ j ∈ t,N j
  have hAm : Meromorphic A := fun z => MeromorphicAt.prod fun i hi => (hM i hi).1 z
  have hBm : Meromorphic B := fun z => MeromorphicAt.prod fun j hj => (hN j hj).1 z
  have hopen : IsOpen {w : ℂ | (3:ℝ)/2 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have he2 : A =ᶠ[𝓝[≠] (2:ℂ)] Q*B := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [hopen.mem_nhds (show (3:ℝ)/2 < (2:ℂ).re by norm_num)] with z hz
    have ha : A z = ∏ i ∈ s,fieldLSeries (hF i) W z := by
      simp only [A,Finset.prod_apply]
      exact Finset.prod_congr rfl fun i hi => (hM i hi).2 z hz
    have hb : B z = ∏ j ∈ t,fieldLSeries (hG j) W z := by
      simp only [B,Finset.prod_apply]
      exact Finset.prod_congr rfl fun j hj => (hN j hj).2 z hz
    rw [Pi.mul_apply,ha,hb]
    exact hQ z hz
  have he1 := mero_eq hAm.meromorphicOn (hQm.mul hBm).meromorphicOn he2 1
  have ho := meromorphicOrderAt_congr he1
  rw [meromorphicOrderAt_mul_of_ne_zero (hQa 1 (by norm_num)).1 (hQa 1 (by norm_num)).2] at ho
  dsimp [A,B] at ho
  rw [meromorphicOrderAt_prod (fun i hi => (hM i hi).1 1),
    meromorphicOrderAt_prod (fun j hj => (hN j hj).1 1)] at ho
  exact ho

/-- A normalized meromorphic continuation of the elliptic Hasse–Weil series
over an intermediate field becomes holomorphic at one exactly when its actual
central order is nonnegative. This also constructs the valid normalization
when the initially specified value at a removable singularity was wrong. -/
theorem hasMeromorphicHasseWeilL_of_fieldOrder_nonneg
    {F : IntermediateField ℚ ℂ} [NumberField F] (h : K≤F)
    (W : WeierstrassCurve K) (M : ℂ → ℂ)
    (hM : HasMeromorphicFieldLSeries h W M)
    (hord : 0 ≤ meromorphicOrderAt M 1) :
    letI := incAlg h
    ∃ N, HasMeromorphicHasseWeilL (W.baseChange F) N ∧
      meromorphicOrderAt N 1 = meromorphicOrderAt M 1 := by
  letI := incAlg h
  let N := toMeromorphicNFOn M Set.univ
  have hnf (z : ℂ) : MeromorphicNFAt N z :=
    meromorphicNFOn_toMeromorphicNFOn M _ (Set.mem_univ z)
  have ho : meromorphicOrderAt N 1 = meromorphicOrderAt M 1 :=
    meromorphicOrderAt_toMeromorphicNFOn hM.1.meromorphicOn (Set.mem_univ 1)
  refine ⟨N,⟨fun z => (hnf z).meromorphicAt,
    (hnf 1).meromorphicOrderAt_nonneg_iff_analyticAt.mp (ho.symm ▸ hord),?_⟩,ho⟩
  intro z hz
  have hopen : IsOpen {w : ℂ | (3:ℝ)/2 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have he : M =ᶠ[𝓝 z] (W.baseChange F).LSeries := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact hM.2 w hw
  have hMa : AnalyticAt ℂ M z := (analyticOnNhd_numberField_LSeries (W.baseChange F) z hz).congr he.symm
  change toMeromorphicNFOn M Set.univ z = (W.baseChange F).LSeries z
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hM.1.meromorphicOn (Set.mem_univ z),
    toMeromorphicNFAt_eq_self.mpr hMa.meromorphicNFAt]
  exact hM.2 z hz

/-- The integer order of a genuine nonzero meromorphic field continuation. -/
def fieldCentralOrder {F : IntermediateField ℚ ℂ} [NumberField F]
    {h : K≤F} {W : WeierstrassCurve K} {M : ℂ→ℂ}
    (hm : HasMeromorphicFieldLSeries h W M) : ℤ :=
  (meromorphicOrderAt M 1).untop (fieldContinuation_ne_top hm 1)

theorem coe_fieldCentralOrder {F : IntermediateField ℚ ℂ} [NumberField F]
    {h : K≤F} {W : WeierstrassCurve K} {M : ℂ→ℂ}
    (hm : HasMeromorphicFieldLSeries h W M) :
    ((fieldCentralOrder hm : ℤ):WithTop ℤ) = meromorphicOrderAt M 1 :=
  WithTop.coe_untop _ _

theorem fieldCentralOrder_nonneg {F : IntermediateField ℚ ℂ} [NumberField F]
    {h : K≤F} {W : WeierstrassCurve K} {M : ℂ→ℂ}
    (hm : HasMeromorphicFieldLSeries h W M) (ha : AnalyticAt ℂ M 1) :
    0≤fieldCentralOrder hm := by
  apply WithTop.coe_le_coe.mp
  rw [coe_fieldCentralOrder hm,WithTop.coe_zero]
  exact ha.meromorphicOrderAt_nonneg

/-- Integer-order identity with arbitrary nonnegative multiplicities on
both sides of an actual induced-character equality. The multiplicities
are realized by repeated genuine fields, not by a new analytic claim. -/
theorem fieldLSeries_permutation_weightedOrder
    {ι : Type} [Fintype ι] (F : ι→IntermediateField ℚ ℂ)
    [∀ i, NumberField (F i)] (hF : ∀ i,K≤F i)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (M : ι→ℂ→ℂ) (hm : ∀ i,HasMeromorphicFieldLSeries (hF i) W (M i))
    (a b : ι→ℕ)
    (hchar : (∑ i,a i • ((Artin.triv qbar (GK (F i))).ind (hF i)).character) =
      ∑ i,b i • ((Artin.triv qbar (GK (F i))).ind (hF i)).character) :
    (∑ i,(a i:ℤ)*fieldCentralOrder (hm i)) =
      ∑ i,(b i:ℤ)*fieldCentralOrder (hm i) := by
  let A : (Σ i,Fin (a i))→IntermediateField ℚ ℂ := fun i => F i.1
  let B : (Σ i,Fin (b i))→IntermediateField ℚ ℂ := fun i => F i.1
  letI (i : Σ j,Fin (a j)) : NumberField (A i) := inferInstanceAs (NumberField (F i.1))
  letI (i : Σ j,Fin (b j)) : NumberField (B i) := inferInstanceAs (NumberField (F i.1))
  have ha (i : Σ j,Fin (a j)) : K≤A i := hF i.1
  have hb (i : Σ j,Fin (b j)) : K≤B i := hF i.1
  have hc : (∑ i ∈ (Finset.univ:Finset (Σ j,Fin (a j))),
      ((Artin.triv qbar (GK (A i))).ind (ha i)).character) =
      ∑ j ∈ (Finset.univ:Finset (Σ i,Fin (b i))),
        ((Artin.triv qbar (GK (B j))).ind (hb j)).character := by
    rw [Fintype.sum_sigma,Fintype.sum_sigma]
    change (∑ i, ∑ _ : Fin (a i), ((Artin.triv qbar (GK (F i))).ind (hF i)).character) =
      ∑ i, ∑ _ : Fin (b i), ((Artin.triv qbar (GK (F i))).ind (hF i)).character
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin] using hchar
  have hor := fieldLSeries_permutation_centralOrder Finset.univ Finset.univ A B ha hb hc W
    (fun i => M i.1) (fun i => M i.1) (fun i _ => hm i.1) (fun i _ => hm i.1)
  simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hor
  have hmap (w : ι→ℕ) :
      ((∑ i,(w i:ℤ)*fieldCentralOrder (hm i) : ℤ):WithTop ℤ) =
        ∑ i,w i • meromorphicOrderAt (M i) 1 := by
    change WithTop.addHom (∑ i,(w i:ℤ)*fieldCentralOrder (hm i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← coe_fieldCentralOrder (hm i),← WithTop.coe_nsmul]
    congr 1
  apply WithTop.coe_eq_coe.mp
  rw [hmap a,hmap b,hor]

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
