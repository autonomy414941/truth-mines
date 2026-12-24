module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerIntrinsicWick
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! The genuinely nonseparated compact Schwartz cut of the OS analytic
reconstruction. A single finite seminorm bound works uniformly on each
physical reflected chart. -/

open Filter Set MeasureTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open scoped BigOperators FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- A genuine smooth compact mask for a compact set inside any open local
test chart, retaining the support in that chart. -/
theorem exists_schwartz_mask {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ a : 𝓢(E,ℂ), HasCompactSupport (a : E → ℂ) ∧
      tsupport (a : E → ℂ) ⊆ U ∧ EqOn (a : E → ℂ) (fun _ => 1) K := by
  obtain ⟨V,hV,hKV,hVU,hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨g,hg,_,hgS,hgK⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hV hK.isClosed hKV
  let b : E → ℂ := Complex.ofReal ∘ g
  have hbe : Function.support b = V := by
    rw [← hgS]
    ext x
    simp [b, Function.mem_support]
  have hb : HasCompactSupport b := by rw [HasCompactSupport, tsupport, hbe]; exact hVc
  let a := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  refine ⟨a,hb,?_,?_⟩
  · change closure (Function.support b) ⊆ U
    rwa [hbe]
  · intro x hx
    change (g x : ℂ) = 1
    rw [(hgK x).mp hx, Complex.ofReal_one]

abbrev Tuples (n : ℕ) := Fin n → Euclidean4

def strictChronological {n : ℕ} (x : Tuples n) : Prop :=
  StrictMono (fun i => x i 0)

theorem strictChronological_open (n : ℕ) :
    IsOpen {x : Tuples n | strictChronological x} := by
  have ct (i : Fin n) : Continuous (fun x : Tuples n => x i 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (continuous_apply i)
  have e : {x : Tuples n | strictChronological x} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x | i < j → x i 0 < x j 0} := by
    ext x
    simp only [strictChronological, mem_ofPred_eq, mem_iInter, StrictMono]
  rw [e]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i < j
  · simpa only [hij, true_implies] using isOpen_lt (ct i) (ct j)
  · simp [hij]

def chamber (n : ℕ) : Set (Tuples n) := {x | PositiveTimeChamber x}

theorem positiveChamber_open (n : ℕ) : IsOpen (chamber n) := by
  have ct (i : Fin n) : Continuous (fun x : Tuples n => x i 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (continuous_apply i)
  have he : chamber n =
      (⋂ i : Fin n, {x : Tuples n | 0 < x i 0}) ∩ {x | strictChronological x} := by
    ext x
    simp only [chamber, PositiveTimeChamber, strictChronological, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (ct i)).inter
    (strictChronological_open n)

theorem positiveOrdered_of_tsupport {n : ℕ} (a : Test n)
    (ha : tsupport (a : Tuples n → ℂ) ⊆ chamber n) : PositiveOrdered a := by
  intro x hx
  have he : x ∉ tsupport (a : Tuples n → ℂ) := fun hy => hx (ha hy)
  refine ⟨image_eq_zero_of_notMem_tsupport he, fun j => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hb
  exact he (tsupport_iteratedFDeriv_subset j hb)






abbrev Flat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 4)

def flat (n : ℕ) : Tuples n ≃L[ℝ] Flat n :=
  (show Tuples n ≃ₗ[ℝ] Flat n from
    { toFun := fun x => WithLp.toLp 2 (fun ij => x ij.1 ij.2)
      invFun := fun y i => WithLp.toLp 2 (fun j => y (i,j))
      left_inv := by intro x; rfl
      right_inv := by intro y; ext ⟨i,j⟩; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }).toContinuousLinearEquiv

private theorem timeFlip_twice (x : Euclidean4) : timeFlip (timeFlip x) = x := by
  ext i
  simp only [timeFlip_apply]
  split <;> simp_all

def cutL {m n : ℕ} (x : Tuples (m+n)) : Tuples m :=
  fun i => timeFlip (x (Fin.castAdd n (Fin.rev i)))

def cutR {m n : ℕ} (x : Tuples (m+n)) : Tuples n :=
  fun i => x (Fin.natAdd m i)

/-- The physical chart stores the actually reflected and reversed left
block and the unchanged right block, with unequal block lengths allowed. -/
def joined {m n : ℕ} : Tuples (m+n) ≃L[ℝ] WithLp 2 (Flat m × Flat n) :=
  (show Tuples (m+n) ≃ₗ[ℝ] WithLp 2 (Flat m × Flat n) from
    { toFun := fun x => WithLp.toLp 2 (flat m (cutL x), flat n (cutR x))
      invFun := fun X => Fin.append
        (fun i => timeFlip ((flat m).symm X.fst (Fin.rev i))) ((flat n).symm X.snd)
      left_inv := by
        intro x
        funext j
        refine Fin.addCases ?_ ?_ j
        · intro i
          simp only [WithLp.toLp_fst, ContinuousLinearEquiv.symm_apply_apply,
            Fin.append_left, cutL, Fin.rev_rev, timeFlip_twice]
        · intro i
          simp only [WithLp.toLp_snd, ContinuousLinearEquiv.symm_apply_apply,
            Fin.append_right, cutR]
      right_inv := by
        intro X
        have e₁ :
          cutL (Fin.append (fun i => timeFlip ((flat m).symm X.fst (Fin.rev i)))
            ((flat n).symm X.snd)) = (flat m).symm X.fst := by
          funext i
          simp only [cutL, Fin.append_left, Fin.rev_rev, timeFlip_twice]
        have e₂ :
          cutR (Fin.append (fun i => timeFlip ((flat m).symm X.fst (Fin.rev i)))
            ((flat n).symm X.snd)) = (flat n).symm X.snd := by
          funext i
          simp only [cutR, Fin.append_right]
        simp only [e₁, e₂, ContinuousLinearEquiv.apply_symm_apply]
        rfl
      map_add' := by
        intro x y
        have e₁ : cutL (x+y) = cutL x+cutL y := by
          funext i; simpa only [cutL, Pi.add_apply] using timeFlip.map_add (x _) (y _)
        have e₂ : cutR (x+y) = cutR x+cutR y := rfl
        rw [e₁, e₂, map_add, map_add]
        rfl
      map_smul' := by
        intro r x
        have e₁ : cutL (r • x) = r • cutL x := by
          funext i; simpa only [cutL, Pi.smul_apply] using timeFlip.map_smul r (x _)
        have e₂ : cutR (r • x) = r • cutR x := rfl
        rw [e₁, e₂, map_smul, map_smul]
        rfl }).toContinuousLinearEquiv

private theorem joined_apply {m n : ℕ} (x : Tuples (m+n)) :
    joined x = WithLp.toLp 2 (flat m (cutL x), flat n (cutR x)) := rfl

def physicalMode {n : ℕ} (a : Test n) (w : Flat n) : Test n :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n)
      (maskedPhase (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n).symm a) w)

@[simp] theorem physicalMode_apply {n : ℕ} (a : Test n) (w : Flat n) (x : Tuples n) :
    physicalMode a w x = phase w (flat n x) * a x := by
  simp only [physicalMode, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    maskedPhase_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem physicalMode_positive {n : ℕ} (a : Test n)
    (ha : tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x}) (w : Flat n) :
    PositiveOrdered (physicalMode a w) := by
  apply positiveOrdered_of_tsupport
  have hE : ((physicalMode a w : Test n) : Tuples n → ℂ) = (phase w ∘ flat n) * a := by
    funext x
    exact physicalMode_apply a w x
  rw [hE]
  exact tsupport_mul_subset_right.trans ha

def gramMask {n : ℕ} (a : Test n) :
    𝓢(WithLp 2 (Flat n × Flat n),ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ joined.symm (reflectedTestPair timeFlip a a)

private theorem gramMode_eq {n : ℕ} (a : Test n) (w : Flat n) :
    reflectedTestPair timeFlip (physicalMode a w) (physicalMode a w) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ joined
        (maskedPhase (gramMask a) (WithLp.toLp 2 (-w,w))) := by
  ext x
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    maskedPhase_apply, gramMask, ContinuousLinearEquiv.symm_apply_apply]
  rw [joined_apply, phase_prod]
  simp only [reflectedTestPair_apply, physicalMode_apply, star_mul, phase_neg_conj]
  unfold cutL cutR
  ring

private theorem norm_doubledFreq {n : ℕ} (w : Flat n) :
    ‖WithLp.toLp 2 (-w,w)‖ ≤ 2*‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]
  nlinarith [sq_nonneg ‖w‖]

def modeWord {n : ℕ} (a : Test n)
    (ha : tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x}) (w : Flat n) :
    PositiveWord PUnit := makeWord (physicalMode a w) (physicalMode_positive a ha w)

/-- The exact mixed matrix coefficient of two native positive words,
including the diagonal Fourier mode and the vacuum. -/
theorem quantize_word_pair {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (a : Test m) (b : Test n) (ha : PositiveOrdered a) (hb : PositiveOrdered b) :
    inner ℂ (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord a ha)))
      (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord b hb))) =
      F (m+n) (fun _ => PUnit.unit) (reflectedTestPair timeFlip a b) := by
  rw [FormDomain.inner_quantize]
  change schwingerPair F (wordPolynomial (makeWord a ha)) (wordPolynomial (makeWord b hb)) = _
  simp only [wordPolynomial, schwingerPair, realizePolynomial_single, one_smul, star_star]
  rfl

/-- A fixed positive-chart mask gives genuine Fourier-mode OS vectors of
polynomial norm. The estimate follows from the original Schwinger
distribution on the reflected diagonal, not a separate norm hypothesis. -/
private theorem physical_mode_hilbert_norm {F : Family PUnit} (h : ReflectedOSTimeData F)
    {n : ℕ} (a : Test n) (ha : tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x}) :
    ∃ M : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ w : Flat n,
      ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (modeWord a ha w))‖
        ≤ A*(1+‖w‖)^M := by
  let T : Test (n+n) →L[ℂ] ℂ := F (n+n) (fun _ => PUnit.unit)
  let L := T.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (joined (m := n) (n := n)))
  obtain ⟨M,A,hA,hpoly⟩ := functional_maskedPhase_polynomial L (gramMask a)
  refine ⟨M, 1+A*2^M, by positivity, fun w => ?_⟩
  let Q := FormDomain.quantize (schwingerForm F h.reflected)
  let v := wordPolynomial (modeWord a ha w)
  have hnorm : ‖Q v‖^2 = ‖T (reflectedTestPair timeFlip (physicalMode a w) (physicalMode a w))‖ := by
    have hinner : inner ℂ (Q v) (Q v) =
        T (reflectedTestPair timeFlip (physicalMode a w) (physicalMode a w)) := by
      exact quantize_word_pair h (physicalMode a w) (physicalMode a w)
        (physicalMode_positive a ha w) (physicalMode_positive a ha w)
    rw [← hinner, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  have hp := hpoly (WithLp.toLp 2 (-w,w))
  change ‖T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ joined
    (maskedPhase (gramMask a) (WithLp.toLp 2 (-w,w))))‖ ≤ _ at hp
  rw [← gramMode_eq] at hp
  have he : 1+‖WithLp.toLp 2 (-w,w)‖ ≤ 2 * (1+‖w‖) := by linarith [norm_doubledFreq w]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1+‖WithLp.toLp 2 (-w,w)‖ by positivity) he M
  rw [mul_pow] at hpow
  have hq := hp.trans (mul_le_mul_of_nonneg_left hpow hA)
  rw [← hnorm, ← mul_assoc] at hq
  have hbase : 1 ≤ (1+‖w‖)^M := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg w))
  change ‖Q v‖ ≤ _
  nlinarith [sq_nonneg (‖Q v‖-1)]



def joinFreq {m n : ℕ} (w : Flat (m+n)) : WithLp 2 (Flat m × Flat n) :=
  ((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint w

private theorem joined_phase {m n : ℕ} (w : Flat (m+n)) (x : Tuples (m+n)) :
    phase w (flat (m+n) x) =
      phase (joinFreq w).fst (flat m (cutL x)) *
        phase (joinFreq w).snd (flat n (cutR x)) := by
  have h (v) :
      ((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap v =
        flat (m+n) ((joined (m := m) (n := n)).symm v) := rfl
  have h0 : phase w (0 : Flat (m+n)) = 1 := by
    simp only [phase_apply, inner_zero_right, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero]
  have z := phase_comp_affine
    ((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap
    (0 : Flat (m+n)) w (joined x)
  rw [add_zero, h, ContinuousLinearEquiv.symm_apply_apply, h0, one_mul] at z
  rw [z]
  change phase (joinFreq w) (WithLp.toLp 2 (flat m (cutL x), flat n (cutR x))) = _
  simpa only [show WithLp.toLp 2 ((joinFreq w).fst, (joinFreq w).snd) = joinFreq w by rfl] using
    phase_prod (joinFreq w).fst (joinFreq w).snd (flat m (cutL x)) (flat n (cutR x))

/-- A whole-configuration Fourier mode on a fixed reflected cut splits
into the permitted true OS words; the adjoint left sign is essential. -/
private theorem whole_mode_split {m n : ℕ} (a : Test m) (b : Test n) (w : Flat (m+n)) :
    physicalMode (reflectedTestPair timeFlip a b) w =
      reflectedTestPair timeFlip (physicalMode a (-(joinFreq w).fst)) (physicalMode b (joinFreq w).snd) := by
  ext x
  rw [physicalMode_apply, joined_phase]
  simp only [reflectedTestPair_apply, physicalMode_apply, star_mul, phase_neg_conj, neg_neg]
  unfold cutL cutR
  ring

private theorem joined_left_freq_le {m n : ℕ} (w : Flat (m+n)) :
    ‖-(joinFreq (m := m) (n := n) w).fst‖ ≤
      ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖*‖w‖ := by
  rw [norm_neg]
  exact (WithLp.norm_fst_le (Flat m) (joinFreq w)).trans (ContinuousLinearMap.le_opNorm _ w)

private theorem joined_right_freq_le {m n : ℕ} (w : Flat (m+n)) :
    ‖(joinFreq (m := m) (n := n) w).snd‖ ≤
      ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖*‖w‖ := by
  exact (WithLp.norm_snd_le (Flat m) (joinFreq w)).trans (ContinuousLinearMap.le_opNorm _ w)





theorem cutL_cont {m n : ℕ} : Continuous (cutL (m := m) (n := n)) :=
  continuous_pi fun i => timeFlip.continuous.comp (continuous_apply (Fin.castAdd n (Fin.rev i)))

theorem cutR_cont {m n : ℕ} : Continuous (cutR (m := m) (n := n)) :=
  continuous_pi fun i => continuous_apply (Fin.natAdd m i)

private theorem reflected_pair_compact {m n : ℕ} {a : Test m} {b : Test n}
    (ha : HasCompactSupport (a : Tuples m → ℂ)) (hb : HasCompactSupport (b : Tuples n → ℂ)) :
    HasCompactSupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ) := by
  let J : (Tuples m × Tuples n) → Tuples (m+n) :=
    fun p => joined.symm (WithLp.toLp 2 (flat m p.1, flat n p.2))
  have hJ : Continuous J := (joined (m := m) (n := n)).symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 (Flat m) (Flat n)).comp
      (((flat m).continuous.comp continuous_fst).prodMk ((flat n).continuous.comp continuous_snd)))
  let K := J '' ((tsupport (a : Tuples m → ℂ)) ×ˢ (tsupport (b : Tuples n → ℂ)))
  have hK : IsCompact K := (ha.prod hb).image hJ
  unfold HasCompactSupport
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal ?_ hK.isClosed
  intro x hx
  have hx' : star (a (cutL x)) * b (cutR x) ≠ 0 := by
    change reflectedTestPair timeFlip a b x ≠ 0 at hx
    rw [reflectedTestPair_apply] at hx
    unfold cutL cutR
    exact hx
  refine ⟨(cutL x,cutR x), ⟨subset_closure ?_, subset_closure (right_ne_zero_of_mul hx')⟩, ?_⟩
  · intro ha0
    exact hx' (by rw [ha0,star_zero,zero_mul])
  · change joined.symm (joined x) = x
    exact joined.symm_apply_apply x




open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

/-- Uniform in the test coefficients: physical cut masks determine a fixed
polynomial order and constant bounding every analytic matrix coefficient. -/
private theorem quantitative_mode_series {F : Family PUnit} (h : ReflectedOSTimeData F)
    {ι : Type*} {m n : ℕ} (a : Test m) (b : Test n)
    (ha : tsupport (a : Tuples m → ℂ) ⊆ {x | PositiveTimeChamber x})
    (hb : tsupport (b : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x})
    (u : ι → Flat m) (v : ι → Flat n) (R : ι → ℝ)
    (hR : ∀ i, 0 ≤ R i) {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hu : ∀ i, ‖u i‖ ≤ A₁*(1+R i)) (hv : ∀ i, ‖v i‖ ≤ A₂*(1+R i))
    (p q : ℕ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hpol₁ : ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected)
      (wordPolynomial (modeWord a ha w))‖ ≤ B₁*(1+‖w‖)^p)
    (hpol₂ : ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected)
      (wordPolynomial (modeWord b hb w))‖ ≤ B₂*(1+‖w‖)^q) :
    let C₁ := B₁*(1+A₁)^p
    let C₂ := B₂*(1+A₂)^q
    ∀ (φ : Test (m+n)) (c : ι → ℂ),
      (∀ t : ℕ, Summable (fun i => ‖c i‖*(1+R i)^t)) →
      HasSum (fun i => c i • reflectedTestPair timeFlip (physicalMode a (u i)) (physicalMode b (v i))) φ →
      ∃ H : ℂ → ℂ,
        DifferentiableOn ℂ H openHalf ∧ ContinuousOn H closedHalf ∧
        (∀ t : ℝ≥0, H (realComplex t) = F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ)) ∧
        (∀ z ∈ closedHalf, ‖H z‖ ≤ (C₁*C₂) * ∑' i, ‖c i‖ * (1+R i)^(p+q)) := by
  intro C₁ C₂
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let J := FormDomain.quantize (schwingerForm F h.reflected)
  let P := fun i => wordPolynomial (modeWord a ha (u i))
  let Q := fun i => wordPolynomial (modeWord b hb (v i))
  have h₁ (i) : ‖J (P i)‖ ≤ C₁*(1+R i)^p := by
    refine (hpol₁ _).trans ?_
    have hm : 1+‖u i‖ ≤ (1+A₁)*(1+R i) := by linarith [hu i, hR i, mul_add A₁ 1 (R i)]
    have he := pow_le_pow_left₀ (show 0 ≤ 1+‖u i‖ by positivity) hm p
    rw [mul_pow] at he
    exact (mul_le_mul_of_nonneg_left he hB₁).trans_eq (by simp [C₁,mul_assoc])
  have h₂ (i) : ‖J (Q i)‖ ≤ C₂*(1+R i)^q := by
    refine (hpol₂ _).trans ?_
    have hm : 1+‖v i‖ ≤ (1+A₂)*(1+R i) := by linarith [hv i, hR i, mul_add A₂ 1 (R i)]
    have he := pow_le_pow_left₀ (show 0 ≤ 1+‖v i‖ by positivity) hm q
    rw [mul_pow] at he
    exact (mul_le_mul_of_nonneg_left he hB₂).trans_eq (by simp [C₂,mul_assoc])
  intro φ c hc hx
  have hpt (i) : ‖c i‖ * (‖J (P i)‖ * ‖J (Q i)‖) ≤
      (C₁*C₂)*(‖c i‖*(1+R i)^(p+q)) := by
    calc
      _ ≤ ‖c i‖*((C₁*(1+R i)^p)*(C₂*(1+R i)^q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (h₁ i) (h₂ i) (norm_nonneg _)
          (mul_nonneg hC₁ (pow_nonneg (add_nonneg zero_le_one (hR i)) p))) (norm_nonneg _)
      _ = _ := by rw [pow_add]; ring
  have hm := (hc (p+q)).mul_left (C₁*C₂)
  have hB := hm.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hpt
  refine ⟨boundedGapSeries h P Q c, boundedGapSeries_hol h P Q c hB,
    boundedGapSeries_continuousOn h P Q c hB, ?_, ?_⟩
  · intro t
    rw [boundedGapSeries_real]
    let T : Test (m+n) →L[ℂ] ℂ := F (m+n) (fun _ => PUnit.unit)
    let A := T.comp (jointAdvance m n t)
    have hsum : HasSum (fun i => c i * schwingerPair F (P i) (advancePolynomial t (Q i)))
        (F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ)) := by
      apply (A.hasSum hx).congr_fun
      intro i
      rw [map_smul, smul_eq_mul]
      congr 1
      exact (jointAdvance_word (physicalMode a (u i)) (physicalMode b (v i))
        (physicalMode_positive a ha (u i)) (physicalMode_positive b hb (v i)) t).symm
    exact hsum.tsum_eq
  · intro z hz
    refine (boundedGapSeries_norm_le h P Q c hB hz).trans ?_
    rw [← tsum_mul_left]
    exact hB.tsum_le_tsum hpt hm




private theorem fixed_physical_cut_masks {m n : ℕ} (K : Set (Tuples (m+n)))
    (hK : IsCompact K) (hKU : ∀ x ∈ K, PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)) :
    ∃ (a : Test m) (b : Test n),
      (tsupport (a : Tuples m → ℂ) ⊆ {x | PositiveTimeChamber x}) ∧
      (tsupport (b : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x}) ∧
      HasCompactSupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ) ∧
      (∀ x ∈ K, reflectedTestPair timeFlip a b x = 1) := by
  have hL := hK.image (cutL_cont (m := m) (n := n))
  have hR := hK.image (cutR_cont (m := m) (n := n))
  obtain ⟨a,ha,haU,ha1⟩ := exists_schwartz_mask hL (positiveChamber_open m)
    (by rintro _ ⟨x,hx,rfl⟩; exact (hKU x hx).1)
  obtain ⟨b,hb,hbU,hb1⟩ := exists_schwartz_mask hR (positiveChamber_open n)
    (by rintro _ ⟨x,hx,rfl⟩; exact (hKU x hx).2)
  refine ⟨a,b,haU,hbU,reflected_pair_compact ha hb,fun x hx => ?_⟩
  rw [reflectedTestPair_apply]
  change star (a (cutL x))*b (cutR x) = 1
  rw [ha1 ⟨x,hx,rfl⟩,hb1 ⟨x,hx,rfl⟩,star_one,mul_one]

/-- The original exact Euclidean reindexing isometry of a flattened cut. -/
def cutCoordIsometry (n : ℕ) : Flat n ≃ₗᵢ[ℝ] Eucl (n*4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv

def cutCoordEquiv (n : ℕ) : Flat n ≃L[ℝ] Eucl (n*4) :=
  (cutCoordIsometry n).toContinuousLinearEquiv

/-- The same physical reflected cut with prescribed masks, affine chart, and explicit word growth bounds. -/
theorem compact_physical_gap_explicit {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (K₀ : Set (Tuples (m+n))) (a : Test m) (b : Test n)
    (ha : tsupport (a : Tuples m → ℂ) ⊆ {x | PositiveTimeChamber x})
    (hb : tsupport (b : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x})
    (hm₀ : ∀ x ∈ K₀, reflectedTestPair timeFlip a b x = 1)
    (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4)) (α : Eucl ((m+n)*4))
    (hcell : {x | L x+α ∈
      ((flat (m+n)).trans (cutCoordEquiv (m+n))) '' (K₀ ∪ tsupport
        (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ))} ⊆
      TruthMines.Core.Geometry.openUnitCube ((m+n)*4))
    (p q : ℕ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hpol₁ : ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected)
      (wordPolynomial (modeWord a ha w))‖ ≤ B₁*(1+‖w‖)^p)
    (hpol₂ : ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected)
      (wordPolynomial (modeWord b hb w))‖ ≤ B₂*(1+‖w‖)^q) :
    let A := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
    let B := ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖
    let C := ((B₁*(1+A*B)^p)*(B₂*(1+A*B)^q)) *
      (∑' j : KVec ((m+n)*4), ∏ i, intWeight (j i))
    ∀ (φ : Test (m+n)), tsupport (φ : Tuples (m+n) → ℂ) ⊆ K₀ →
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H openHalf ∧ ContinuousOn H closedHalf ∧
      (∀ t : ℝ≥0, H (realComplex t) = F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ)) ∧
      (∀ z ∈ closedHalf, ‖H z‖ ≤ C * weightedTorusCost (affinePull (L.trans (cutCoordEquiv (m+n)).symm)
        ((cutCoordEquiv (m+n)).symm α)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm φ)) (p+q)) := by
  dsimp only
  let d := (m+n)*4
  let e := cutCoordEquiv (m+n)
  let Q := (flat (m+n)).trans e
  let γ := reflectedTestPair timeFlip a b
  let K := Q '' (K₀ ∪ tsupport (γ : Tuples (m+n) → ℂ))
  let P := L.trans e.symm
  let β := e.symm α
  let D : Test (m+n) →L[ℂ] 𝓢(Flat (m+n),ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm
  let C : 𝓢(Flat (m+n),ℂ) →L[ℂ] Test (m+n) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n))

  let NCLM := (affinePull P β).comp D
  let η : Eucl d := -P.symm β
  let w (j : KVec d) := P.symm.toContinuousLinearMap.adjoint (latticePoint j)
  let A := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
  let B := ‖P.symm.toContinuousLinearMap.adjoint‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hw (j : KVec d) : ‖w j‖ ≤ B*‖latticePoint j‖ := ContinuousLinearMap.le_opNorm _ _
  have hwl (j : KVec d) : ‖-(joinFreq (m := m) (n := n) (w j)).fst‖ ≤ A*B*(1+‖latticePoint j‖) :=
    (joined_left_freq_le (w j)).trans ((mul_le_mul_of_nonneg_left (hw j) hA).trans
      (by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left zero_le_one))
  have hwr (j : KVec d) : ‖(joinFreq (m := m) (n := n) (w j)).snd‖ ≤ A*B*(1+‖latticePoint j‖) :=
    (joined_right_freq_le (w j)).trans ((mul_le_mul_of_nonneg_left (hw j) hA).trans
      (by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left zero_le_one))

  let C₀ := (B₁*(1+A*B)^p)*(B₂*(1+A*B)^q)
  let k := p+q
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hext := quantitative_mode_series h a b ha hb
    (fun j => -(joinFreq (m := m) (n := n) (w j)).fst)
    (fun j => (joinFreq (m := m) (n := n) (w j)).snd) (fun j => ‖latticePoint j‖)
    (fun _ => norm_nonneg _) (mul_nonneg hA hB) (mul_nonneg hA hB) hwl hwr p q B₁ B₂ hB₁ hB₂ hpol₁ hpol₂
  let G := ∑' j : KVec d, ∏ i, intWeight (j i)
  intro φ hφ
  have hm (x : Tuples (m+n)) : φ x * γ x = φ x := by
    by_cases hx : x ∈ tsupport (φ : Tuples (m+n) → ℂ)
    · have hh : γ x = 1 := hm₀ x (hφ hx)
      rw [hh,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  let f₀ := NCLM φ
  let g₀ := affinePull P β (D γ)
  have hf_eval (p : Eucl d) :
      f₀ p = φ (Q.symm (L p+α)) := by
    simp only [f₀, NCLM, ContinuousLinearMap.comp_apply, D, Q, P, β, affinePull_apply, ContinuousLinearEquiv.trans_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_add]
    rfl
  have hg_eval (p : Eucl d) :
      g₀ p = γ (Q.symm (L p+α)) := by
    simp only [g₀, D, Q, P, β, affinePull_apply, ContinuousLinearEquiv.trans_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_add]
    rfl
  have hf_cell (x : RVec d) (hx : ¬inOpen x) : f₀ (realPoint x) = 0 := by
    by_contra hne
    have hx' : L (realPoint x)+α ∈ K := by
      refine ⟨Q.symm (L (realPoint x)+α), Or.inl (hφ (subset_closure ?_)), Q.apply_symm_apply _⟩
      change φ (Q.symm _) ≠ 0
      rwa [← hf_eval]
    have hh := hcell (show realPoint x ∈ {p | L p+α ∈ K} from hx')
    exact hx (by simpa [inOpen, realPoint, TruthMines.Core.Geometry.openUnitCube] using hh)
  have hg_cell (x : RVec d) (hx : ¬(∀ i, x i ∈ Ioc (0:ℝ) (0+1))) :
      g₀ (realPoint x) = 0 := by
    by_contra hne
    have hx' : L (realPoint x)+α ∈ K := by
      refine ⟨Q.symm (L (realPoint x)+α), Or.inr (subset_closure ?_), Q.apply_symm_apply _⟩
      change γ (Q.symm _) ≠ 0
      rwa [← hg_eval]
    have hh := hcell (show realPoint x ∈ {p | L p+α ∈ K} from hx')
    exact hx fun i => ⟨(hh i).1, (hh i).2.le.trans (by norm_num)⟩
  have hfg (p : Eucl d) : f₀ p * g₀ p = f₀ p := by
    rw [hf_eval,hg_eval]
    exact hm _
  let c₀ : KVec d → ℂ := fun j => (𝓕 f₀) (latticePoint j)
  let c (j : KVec d) : ℂ := c₀ j * phase (latticePoint j) η
  have hs₀ := hasSum_masked_fourier f₀ g₀ hf_cell hg_cell hfg
  have hs₁ := affinePull_hasSum P.symm η f₀ g₀ c₀ latticePoint hs₀
  have hf' : affinePull P.symm η f₀ = D φ := affinePull_inverse P β _
  have hg' : affinePull P.symm η g₀ = D γ := affinePull_inverse P β _
  rw [hf',hg'] at hs₁
  change HasSum (fun j => c j • maskedPhase (D γ) (w j)) (D φ) at hs₁
  have hs₂ : HasSum (fun j => c j • physicalMode γ (w j)) φ := by
    have hC : C (D φ) = φ := by
      ext x
      simp only [C,D,SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    have ht : HasSum (fun j => c j • C (maskedPhase (D γ) (w j))) (C (D φ)) := by
      simpa only [map_smul] using C.hasSum hs₁
    rw [hC] at ht
    apply ht.congr_fun
    intro j
    congr 1
  simp_rw [show γ = reflectedTestPair timeFlip a b by rfl, whole_mode_split] at hs₂
  have hc (p : ℕ) : Summable (fun j : KVec d => ‖c j‖*(1+‖latticePoint j‖)^p) := by
    simpa only [c,c₀,norm_mul,phase_norm,mul_one] using fourier_sample_weight_summable f₀ p

  obtain ⟨H,Hhol,Hcont,Hreal,Hbound⟩ := hext φ c hc hs₂
  refine ⟨H,Hhol,Hcont,Hreal,fun z hz => (Hbound z hz).trans ?_⟩
  have hsum :=
    (fourier_sample_tsum_weight_bound f₀ k)
  have hsum' : (∑' j : KVec d, ‖c j‖*(1+‖latticePoint j‖)^k) ≤ weightedTorusCost f₀ k * G := by
    simpa only [c,c₀,norm_mul,phase_norm,mul_one,G] using hsum
  refine (mul_le_mul_of_nonneg_left hsum' hC₀).trans_eq ?_
  change C₀*(weightedTorusCost f₀ k*G) = (C₀*G)*weightedTorusCost f₀ k
  ring




/-- A single fixed finite Schwartz seminorm bound for analytic central-gap
continuation on any compact physical cut chart. All auxiliary chart
choices and the derivative order precede the test quantifier. -/
theorem compact_physical_gap_uniform {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (K₀ : Set (Tuples (m+n)))
    (hK₀ : IsCompact K₀)
    (hK₀U : ∀ x ∈ K₀, PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∃ A : Test (m+n) →L[ℂ] 𝓢(Eucl ((m+n)*4),ℂ),
      ∀ (φ : Test (m+n)), tsupport (φ : Tuples (m+n) → ℂ) ⊆ K₀ →
      ∃ H : ℂ → ℂ,
        DifferentiableOn ℂ H openHalf ∧ ContinuousOn H closedHalf ∧
        (∀ t : ℝ≥0, H (realComplex t) = F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ)) ∧
        (∀ z ∈ closedHalf, ‖H z‖ ≤ C * weightedTorusCost (A φ) p) := by
  obtain ⟨a,b,ha,hb,hγc,hm₀⟩ := fixed_physical_cut_masks K₀ hK₀ hK₀U
  let Q := (flat (m+n)).trans (cutCoordEquiv (m+n))
  let K := Q '' (K₀ ∪ tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ))
  have hK : IsCompact K := (hK₀.union hγc).image Q.continuous
  obtain ⟨L,α,hcell⟩ := compact_fits_open_cell hK
  obtain ⟨p,B₁,hB₁,hpol₁⟩ := physical_mode_hilbert_norm h a ha
  obtain ⟨q,B₂,hB₂,hpol₂⟩ := physical_mode_hilbert_norm h b hb
  let A := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
  let B := ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖
  let C := ((B₁*(1+A*B)^p)*(B₂*(1+A*B)^q)) *
    (∑' j : KVec ((m+n)*4), ∏ i, intWeight (j i))
  have hG : 0 ≤ ∑' j : KVec ((m+n)*4), ∏ i, intWeight (j i) :=
    tsum_nonneg fun j => Finset.prod_nonneg fun i _ =>
      TruthMines.Core.Analysis.integerFourierWeight_nonneg (j i)
  have hC : 0 ≤ C := by dsimp only [C,A,B]; positivity
  refine ⟨p+q,C,hC,(affinePull (L.trans (cutCoordEquiv (m+n)).symm)
      ((cutCoordEquiv (m+n)).symm α)).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm),?_⟩
  exact compact_physical_gap_explicit h K₀ a b ha hb hm₀ L α hcell p q B₁ B₂ hB₁ hB₂ hpol₁ hpol₂

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
