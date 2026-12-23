import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualGradedEnergyProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology NNReal SchwartzMap InnerProductSpace FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex
namespace OSWWickCutTensor
set_option maxHeartbeats 600000

private abbrev neutral := LinearIsometryEquiv.refl ℝ Euclidean4

private theorem neutral_apply (x : Euclidean4) : neutral x=x := rfl

private def cutNeutralLeft {m n : ℕ} (x : Tuples (m+n)) : Tuples m :=
  fun i => x (Fin.castAdd n (Fin.rev i))

private def cutNeutralRight {m n : ℕ} (x : Tuples (m+n)) : Tuples n :=
  fun i => x (Fin.natAdd m i)

private def joined {m n : ℕ} : Tuples (m+n) ≃L[ℝ] WithLp 2 (Flat m × Flat n) :=
  (show Tuples (m+n) ≃ₗ[ℝ] WithLp 2 (Flat m × Flat n) from
    { toFun := fun x => WithLp.toLp 2 (flat m (cutNeutralLeft x), flat n (cutNeutralRight x))
      invFun := fun X => Fin.append
        (fun i => (flat m).symm X.fst (Fin.rev i)) ((flat n).symm X.snd)
      left_inv := by
        intro x
        funext j
        refine Fin.addCases ?_ ?_ j
        · intro i
          simp only [WithLp.toLp_fst, ContinuousLinearEquiv.symm_apply_apply,
            Fin.append_left, cutNeutralLeft, Fin.rev_rev]
        · intro i
          simp only [WithLp.toLp_snd, ContinuousLinearEquiv.symm_apply_apply,
            Fin.append_right, cutNeutralRight]
      right_inv := by
        intro X
        have e₁ :
          cutNeutralLeft (Fin.append (fun i => (flat m).symm X.fst (Fin.rev i))
            ((flat n).symm X.snd)) = (flat m).symm X.fst := by
          funext i
          simp only [cutNeutralLeft, Fin.append_left, Fin.rev_rev]
        have e₂ :
          cutNeutralRight (Fin.append (fun i => (flat m).symm X.fst (Fin.rev i))
            ((flat n).symm X.snd)) = (flat n).symm X.snd := by
          funext i
          simp only [cutNeutralRight, Fin.append_right]
        simp only [e₁, e₂, ContinuousLinearEquiv.apply_symm_apply]
        rfl
      map_add' := by
        intro x y
        have e₁ : cutNeutralLeft (x+y) = cutNeutralLeft x+cutNeutralLeft y := rfl
        have e₂ : cutNeutralRight (x+y) = cutNeutralRight x+cutNeutralRight y := rfl
        rw [e₁, e₂, map_add, map_add]
        rfl
      map_smul' := by
        intro r x
        have e₁ : cutNeutralLeft (r • x) = r • cutNeutralLeft x := rfl
        have e₂ : cutNeutralRight (r • x) = r • cutNeutralRight x := rfl
        rw [e₁, e₂, map_smul, map_smul]
        rfl }).toContinuousLinearEquiv

private theorem joined_apply {m n : ℕ} (x : Tuples (m+n)) :
    joined x = WithLp.toLp 2 (flat m (cutNeutralLeft x), flat n (cutNeutralRight x)) := rfl

@[simp] private theorem physicalMode_apply {n : ℕ} (a : Test n) (w : Flat n) (x : Tuples n) :
    physicalMode a w x = phase w (flat n x) * a x := by
  simp only [physicalMode, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    maskedPhase_apply, ContinuousLinearEquiv.symm_apply_apply]

private def gramMask {n : ℕ} (a : Test n) :
    𝓢(WithLp 2 (Flat n × Flat n),ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ joined.symm (reflectedTestPair neutral a a)

private theorem gramMode_eq {n : ℕ} (a : Test n) (w : Flat n) :
    reflectedTestPair neutral (physicalMode a w) (physicalMode a w) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ joined
        (maskedPhase (gramMask a) (WithLp.toLp 2 (-w,w))) := by
  ext x
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    maskedPhase_apply, gramMask, ContinuousLinearEquiv.symm_apply_apply]
  rw [joined_apply, phase_prod]
  simp only [reflectedTestPair_apply, physicalMode_apply, star_mul, phase_neg_conj]
  simp only [neutral_apply]
  unfold cutNeutralLeft cutNeutralRight
  ring

private theorem norm_doubledFreq {n : ℕ} (w : Flat n) :
    ‖WithLp.toLp 2 (-w,w)‖ ≤ 2*‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]
  nlinarith [sq_nonneg ‖w‖]

private def joinFreq {m n : ℕ} (w : Flat (m+n)) : WithLp 2 (Flat m × Flat n) :=
  ((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint w

private theorem joined_phase {m n : ℕ} (w : Flat (m+n)) (x : Tuples (m+n)) :
    phase w (flat (m+n) x) =
      phase (joinFreq w).fst (flat m (cutNeutralLeft x)) *
        phase (joinFreq w).snd (flat n (cutNeutralRight x)) := by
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
  change phase (joinFreq w) (WithLp.toLp 2 (flat m (cutNeutralLeft x), flat n (cutNeutralRight x))) = _
  simpa only [show WithLp.toLp 2 ((joinFreq w).fst, (joinFreq w).snd) = joinFreq w by rfl] using
    phase_prod (joinFreq w).fst (joinFreq w).snd (flat m (cutNeutralLeft x)) (flat n (cutNeutralRight x))

/-- A whole-configuration Fourier mode on a fixed reflected cut splits
into the permitted true OS words; the adjoint left sign is essential. -/
private theorem whole_mode_split {m n : ℕ} (a : Test m) (b : Test n) (w : Flat (m+n)) :
    physicalMode (reflectedTestPair neutral a b) w =
      reflectedTestPair neutral (physicalMode a (-(joinFreq w).fst)) (physicalMode b (joinFreq w).snd) := by
  ext x
  rw [physicalMode_apply, joined_phase]
  simp only [reflectedTestPair_apply, physicalMode_apply, star_mul, phase_neg_conj, neg_neg]
  simp only [neutral_apply]
  unfold cutNeutralLeft cutNeutralRight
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





private theorem cutL_cont {m n : ℕ} : Continuous (cutNeutralLeft (m := m) (n := n)) :=
  continuous_pi fun i => continuous_apply (Fin.castAdd n (Fin.rev i))

private theorem cutR_cont {m n : ℕ} : Continuous (cutNeutralRight (m := m) (n := n)) :=
  continuous_pi fun i => continuous_apply (Fin.natAdd m i)

private theorem reflected_pair_compact {m n : ℕ} {a : Test m} {b : Test n}
    (ha : HasCompactSupport (a : Tuples m → ℂ)) (hb : HasCompactSupport (b : Tuples n → ℂ)) :
    HasCompactSupport (reflectedTestPair neutral a b : Tuples (m+n) → ℂ) := by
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
  have hx' : star (a (cutNeutralLeft x)) * b (cutNeutralRight x) ≠ 0 := by
    change reflectedTestPair neutral a b x ≠ 0 at hx
    rw [reflectedTestPair_apply] at hx
    unfold cutNeutralLeft cutNeutralRight
    exact hx
  refine ⟨(cutNeutralLeft x,cutNeutralRight x), ⟨subset_closure ?_, subset_closure (right_ne_zero_of_mul hx')⟩, ?_⟩
  · intro ha0
    exact hx' (by rw [ha0,star_zero,zero_mul])
  · change joined.symm (joined x) = x
    exact joined.symm_apply_apply x





private theorem gramMode_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : ScalarFamily} (G : ActualWickBorchersGram H W) {n : ℕ} (a : Test n) :
    ∃ M : ℕ,∃ A : ℝ,0≤A ∧ ∀ w : Flat n, ‖G.q n (physicalMode a w)‖≤A*(1+‖w‖)^M := by
  let T : Test (n+n) →L[ℂ] ℂ := W (n+n) (fun _ => PUnit.unit)
  let L := T.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (joined (m := n) (n := n)))
  obtain ⟨M,A,hA,hpoly⟩ := functional_maskedPhase_polynomial L (gramMask a)
  refine ⟨M,1+A*2^M,by positivity,fun w=>?_⟩
  let v := G.q n (physicalMode a w)
  have hnorm : ‖v‖^2 = ‖T (reflectedTestPair neutral (physicalMode a w) (physicalMode a w))‖ := by
    have hG := G.gram n n (physicalMode a w) (physicalMode a w)
    change inner ℂ v v = T (reflectedTestPair neutral (physicalMode a w) (physicalMode a w)) at hG
    rw [←hG]
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  have hp := hpoly (WithLp.toLp 2 (-w,w))
  change ‖T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ joined
    (maskedPhase (gramMask a) (WithLp.toLp 2 (-w,w))))‖≤_ at hp
  rw [←gramMode_eq] at hp
  have he : 1+‖WithLp.toLp 2 (-w,w)‖ ≤ 2 * (1+‖w‖) := by linarith [norm_doubledFreq w]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1+‖WithLp.toLp 2 (-w,w)‖ by positivity) he M
  rw [mul_pow] at hpow
  have hq := hp.trans (mul_le_mul_of_nonneg_left hpow hA)
  rw [←hnorm, ←mul_assoc] at hq
  have hbase : 1≤(1+‖w‖)^M := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg w))
  change ‖v‖≤_
  nlinarith [sq_nonneg (‖v‖-1)]

private theorem compact_scalar_masks {m n : ℕ} (K : Set (Tuples (m+n))) (hK : IsCompact K) :
    ∃ (a : Test m) (b : Test n), HasCompactSupport (reflectedTestPair neutral a b : Tuples (m+n) → ℂ) ∧
      EqOn (reflectedTestPair neutral a b : Tuples (m+n) → ℂ) (fun _=>1) K := by
  have hL := hK.image (cutL_cont (m:=m) (n:=n))
  have hR := hK.image (cutR_cont (m:=m) (n:=n))
  obtain ⟨a,ha,_,ha1⟩ := exists_schwartz_mask hL isOpen_univ (subset_univ _)
  obtain ⟨b,hb,_,hb1⟩ := exists_schwartz_mask hR isOpen_univ (subset_univ _)
  refine ⟨a,b,reflected_pair_compact ha hb,fun x hx=>?_⟩
  simp only [reflectedTestPair_apply,neutral_apply]
  change star (a (cutNeutralLeft x))*b (cutNeutralRight x)=1
  rw [ha1 ⟨x,hx,rfl⟩,hb1 ⟨x,hx,rfl⟩,star_one,mul_one]

/-- All compactly supported joint Schwartz tests admit one genuine
two-block expansion in full Schwartz topology, with summable norm cost
in the actual same Wick Hilbert representation. -/
theorem exists_compact_projective_Wick_cut {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : ScalarFamily} (G : ActualWickBorchersGram H W) {m n : ℕ}
    (φ : Test (m+n)) (hφ : HasCompactSupport (φ : Tuples (m+n)→ℂ)) :
    ∃ (c : KVec ((m+n)*4)→ℂ) (u : KVec ((m+n)*4)→Test m) (v : KVec ((m+n)*4)→Test n),
      HasSum (fun j=>c j • reflectedTestPair neutral (u j) (v j)) φ ∧
      Summable (fun j=>‖c j‖*(‖G.q m (u j)‖*‖G.q n (v j)‖)) := by
  let K₀ := tsupport (φ : Tuples (m+n)→ℂ)
  have hK₀ : IsCompact K₀ := hφ
  obtain ⟨a,b,hγc,hm₀⟩ := compact_scalar_masks K₀ hφ
  let γ := reflectedTestPair neutral a b
  let d := (m+n)*4
  let e : Flat (m+n) ≃L[ℝ] Eucl d :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).toContinuousLinearEquiv
  let Q := (flat (m+n)).trans e
  let K := Q '' (K₀ ∪ tsupport (γ : Tuples (m+n) → ℂ))
  have hK : IsCompact K := (hK₀.union hγc).image Q.continuous
  obtain ⟨L, α, hcell⟩ := compact_fits_open_cell hK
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

  have hm (x : Tuples (m+n)) : φ x * γ x = φ x := by
    by_cases hx : x ∈ tsupport (φ : Tuples (m+n) → ℂ)
    · have hh : γ x = 1 := hm₀ hx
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
      refine ⟨Q.symm (L (realPoint x)+α), Or.inl (subset_closure ?_), Q.apply_symm_apply _⟩
      change φ (Q.symm _) ≠ 0
      rwa [← hf_eval]
    have hh := hcell (show realPoint x ∈ {p | L p+α ∈ K} from hx')
    exact hx (by simpa [inOpen, realPoint] using hh)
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
  simp_rw [show γ = reflectedTestPair neutral a b by rfl, whole_mode_split] at hs₂
  have hc (p : ℕ) : Summable (fun j : KVec d => ‖c j‖*(1+‖latticePoint j‖)^p) := by
    simpa only [c,c₀,norm_mul,phase_norm,mul_one] using fourier_sample_weight_summable f₀ p


  obtain ⟨p,Ap,hAp,hp⟩ := gramMode_norm G a
  obtain ⟨q,Aq,hAq,hq⟩ := gramMode_norm G b
  let R (j : KVec d) := 1+‖latticePoint j‖
  let U (j : KVec d) := -(joinFreq (m:=m) (n:=n) (w j)).fst
  let V (j : KVec d) := (joinFreq (m:=m) (n:=n) (w j)).snd
  have hUp (j : KVec d) : 1+‖U j‖≤(1+A*B)*R j := by
    have hR : 1≤R j := le_add_of_nonneg_right (norm_nonneg _)
    have h := hwl j
    change ‖U j‖≤A*B*R j at h
    nlinarith
  have hVp (j : KVec d) : 1+‖V j‖≤(1+A*B)*R j := by
    have hR : 1≤R j := le_add_of_nonneg_right (norm_nonneg _)
    have h := hwr j
    change ‖V j‖≤A*B*R j at h
    nlinarith
  let Cp := Ap*(1+A*B)^p
  let Cq := Aq*(1+A*B)^q
  have hCp : 0≤Cp := by dsimp [Cp]; positivity
  have hCq : 0≤Cq := by dsimp [Cq]; positivity
  have hp' (j : KVec d) : ‖G.q m (physicalMode a (U j))‖ ≤ Cp*(R j)^p := by
    refine (hp (U j)).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hUp j) _) hAp).trans_eq
      (by rw [mul_pow]; simp [Cp,mul_assoc])
  have hq' (j : KVec d) : ‖G.q n (physicalMode b (V j))‖ ≤ Cq*(R j)^q := by
    refine (hq (V j)).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hVp j) _) hAq).trans_eq
      (by rw [mul_pow]; simp [Cq,mul_assoc])
  refine ⟨c,fun j=>physicalMode a (U j),fun j=>physicalMode b (V j),hs₂,?_⟩
  apply ((hc (p+q)).mul_left (Cp*Cq)).of_nonneg_of_le (fun _=>by positivity)
  intro j
  calc
    _ ≤ ‖c j‖*((Cp*(R j)^p)*(Cq*(R j)^q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hp' j) (hq' j) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = (Cp*Cq)*(‖c j‖*(R j)^(p+q)) := by rw [pow_add]; ring

#print axioms exists_compact_projective_Wick_cut
end OSWWickCutTensor
