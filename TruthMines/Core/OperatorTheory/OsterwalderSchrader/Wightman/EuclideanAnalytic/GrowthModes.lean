module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Apply the actual OS II coordinate-weighted supremum norm to a test with
a radius bound and quantitative Fréchet jets; no continuity-to-seminorm
existence theorem or unspecified derivative order is involved. -/
theorem osGrowthNorm_compact_jet_envelope {n k : ℕ} (f : Test n)
    (R B : ℝ) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hs : ∀ x ∈ tsupport (f : Tuples n → ℂ), ‖x‖ ≤ R)
    (hD : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (f : Tuples n → ℂ) x‖ ≤ B^j) :
    osGrowthNorm k f ≤ (((n:ℝ)+1)*R*B)^k := by
  change sSup _ ≤ _
  apply csSup_le
  · exact ⟨_,0,Nat.zero_le k,0,Fin.elim0,rfl⟩
  · rintro _ ⟨j,hj,x,w,rfl⟩
    by_cases hx : x ∈ tsupport (f : Tuples n → ℂ)
    · have hw : osWeight k x ≤ (((n:ℝ)+1)*R)^k := by
        unfold osWeight
        apply pow_le_pow_left₀ (Real.sqrt_nonneg _) _ k
        apply (Real.sqrt_le_left (by positivity)).2
        have hh : (∑ a : Fin n, ‖x a‖^2) ≤ (n:ℝ)*R^2 := by
          calc
            _ ≤ ∑ _a : Fin n, R^2 := Finset.sum_le_sum (fun a _ =>
              pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x a).trans (hs x hx)) 2)
            _ = _ := by simp [nsmul_eq_mul]
        have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
        have hnR : (n:ℝ)*R^2 ≤ ((n:ℝ)+1)^2*R^2 - R^2 := by
          calc
            _ ≤ (((n:ℝ)+1)^2-1)*R^2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
            _ = _ := by ring
        rw [mul_pow]
        linarith
      have hn : ‖iteratedFDeriv ℝ j (f : Tuples n → ℂ) x
          (fun i => coordinateAxis (w i))‖ ≤ B^k := by
        apply ((iteratedFDeriv ℝ j (f : Tuples n → ℂ) x).le_opNorm _).trans
        apply le_trans _ ((hD j hj x).trans (pow_le_pow_right₀ hB hj))
        apply mul_le_of_le_one_right (norm_nonneg _)
        simpa using Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin j => (1:ℝ))
          (fun _ _ => norm_nonneg _) (fun i _ => norm_coordinateAxis_le (w i))
      simpa only [mul_pow] using mul_le_mul hw hn (by positivity) (by positivity)
    · have he : iteratedFDeriv ℝ j (f : Tuples n → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_iteratedFDeriv_subset _ h))
      rw [he,zero_apply,norm_zero,mul_zero]
      positivity

private theorem cut_norm_jet {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] (L : E →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (f : 𝓢(G,ℂ)) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k ((f : G → ℂ) ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k (f : G → ℂ) (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f := (f : G → ℂ)) f.smooth' x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

theorem reflected_pair_jet_envelope {m n k : ℕ} (a : Test m) (b : Test n) (B D : ℝ)
    (hB : 0 ≤ B)
    (ha : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples m → ℂ) x‖ ≤ B^j)
    (hb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (b : Tuples n → ℂ) x‖ ≤ D^j) :
    ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (reflectedTestPair timeFlip a b :
      Tuples (m+n) → ℂ) x‖ ≤ (B+D)^j := by
  intro j hj x
  let f := (a : Tuples m → ℂ) ∘ reflectedSlots m n
  let g := (b : Tuples n → ℂ) ∘ forwardSlots m n
  let F := Complex.conjLIE ∘ f
  have hf : ContDiff ℝ ∞ f := a.smooth'.comp (reflectedSlots m n).contDiff
  have hg : ContDiff ℝ ∞ g := b.smooth'.comp (forwardSlots m n).contDiff
  have hF : ContDiff ℝ ∞ F := Complex.conjCLE.contDiff.comp hf
  have hleft (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i F x‖ ≤ B^i := by
    change ‖iteratedFDeriv ℝ i (Complex.conjLIE ∘ f) x‖ ≤ _
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact (cut_norm_jet _ (reflectedSlots_norm m n) a _ _).trans (ha i hi _)
  have hright (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i g x‖ ≤ D^i :=
    (cut_norm_jet _ (forwardSlots_norm m n) b _ _).trans (hb i hi _)
  have he : (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ) = fun x => F x*g x := by
    funext x
    rw [reflectedTestPair_apply]
    rfl
  rw [he]
  apply (norm_iteratedFDeriv_mul_le hF hg x (by simp)).trans
  rw [add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [mul_comm (B^i * D^(j-i)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hleft i (hle.trans hj)) (hright (j-i) ((Nat.sub_le _ _).trans hj))
      (norm_nonneg _) (pow_nonneg hB i)) (by positivity)

theorem leftCut_sub_norm {m n : ℕ} (x X : Tuples (m+n)) :
    ‖(cutL x : Tuples m)-cutL X‖ ≤ ‖x-X‖ := by
  change ‖reflectedSlots m n x-reflectedSlots m n X‖ ≤ ‖x-X‖
  rw [← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (reflectedSlots_norm m n))

theorem rightCut_sub_norm {m n : ℕ} (x X : Tuples (m+n)) :
    ‖(cutR x : Tuples n)-cutR X‖ ≤ ‖x-X‖ := by
  change ‖forwardSlots m n x-forwardSlots m n X‖ ≤ ‖x-X‖
  rw [← map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (forwardSlots_norm m n))

theorem reflected_pair_centred_support {m n : ℕ} (X : Tuples (m+n))
    (a : Test m) (b : Test n) {r : ℝ} (hr : 0 ≤ r)
    (ha : tsupport (a : Tuples m → ℂ) ⊆ Metric.closedBall (cutL X) r)
    (hb : tsupport (b : Tuples n → ℂ) ⊆ Metric.closedBall (cutR X) r) :
    tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ) ⊆ Metric.closedBall X r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hp : reflectedTestPair timeFlip a b x ≠ 0 := hx
  rw [reflectedTestPair_apply,mul_ne_zero_iff] at hp
  have hL : ‖(cutL x : Tuples m)-cutL X‖ ≤ r := by
    rw [← dist_eq_norm]
    apply ha (subset_tsupport a _)
    intro he
    apply hp.1
    change star (a (cutL x : Tuples m)) = 0
    rw [he,star_zero]
  have hR : ‖(cutR x : Tuples n)-cutR X‖ ≤ r := by
    rw [← dist_eq_norm]
    exact hb (subset_tsupport b hp.2)
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hr]
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hh := (norm_le_pi_norm ((cutL x : Tuples m)-cutL X) i.rev).trans hL
    change ‖timeFlip (x (Fin.castAdd n i.rev.rev))-timeFlip (X (Fin.castAdd n i.rev.rev))‖ ≤ r at hh
    change ‖x (Fin.castAdd n i)-X (Fin.castAdd n i)‖ ≤ r
    simpa only [Fin.rev_rev,← map_sub timeFlip,LinearIsometryEquiv.norm_map] using hh
  · exact (norm_le_pi_norm ((cutR x : Tuples n)-cutR X) i).trans hR

/-- The zero-centered case of the same reflected support estimate. -/
theorem reflected_pair_radial_support {m n : ℕ} (a : Test m) (b : Test n) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ x ∈ tsupport (a : Tuples m → ℂ), ‖x‖ ≤ R)
    (hb : ∀ x ∈ tsupport (b : Tuples n → ℂ), ‖x‖ ≤ R) :
    ∀ x ∈ tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ), ‖x‖ ≤ R := by
  have hL : cutL (0 : Tuples (m+n)) = (0 : Tuples m) := by
    change reflectedSlots m n 0 = 0
    exact map_zero _
  have hR' : cutR (0 : Tuples (m+n)) = (0 : Tuples n) := by
    change forwardSlots m n 0 = 0
    exact map_zero _
  have ha' : tsupport (a : Tuples m → ℂ) ⊆ Metric.closedBall (cutL (0 : Tuples (m+n))) R := by
    intro x hx
    rw [hL,Metric.mem_closedBall,dist_zero_right]
    exact ha x hx
  have hb' : tsupport (b : Tuples n → ℂ) ⊆ Metric.closedBall (cutR (0 : Tuples (m+n))) R := by
    intro x hx
    rw [hR',Metric.mem_closedBall,dist_zero_right]
    exact hb x hx
  intro x hx
  have h := reflected_pair_centred_support (0 : Tuples (m+n)) a b hR ha' hb' hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using h

/-- The genuine diagonal Gram datum can be tested with quantitative masks
at an arbitrary degree. This is the E0′ input to the explicit mode bound. -/
theorem reflected_pair_growth_envelope {m n k : ℕ} (a : Test m) (b : Test n) (R B D : ℝ)
    (hR : 1 ≤ R) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hsa : ∀ x ∈ tsupport (a : Tuples m → ℂ), ‖x‖ ≤ R)
    (hsb : ∀ x ∈ tsupport (b : Tuples n → ℂ), ‖x‖ ≤ R)
    (ha : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples m → ℂ) x‖ ≤ B^j)
    (hb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (b : Tuples n → ℂ) x‖ ≤ D^j) :
    osGrowthNorm k (reflectedTestPair timeFlip a b) ≤
      ((((m+n:ℕ):ℝ)+1)*R*(B+D))^k :=
  osGrowthNorm_compact_jet_envelope _ R (B+D) hR (by linarith)
    (reflected_pair_radial_support a b (by positivity) hsa hsb)
    (reflected_pair_jet_envelope a b B D (by positivity) ha hb)


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
noncomputable section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open Cut.Wick

/-- The exact E0′ factor controls the true Hilbert norm on every positive
word, including cutoff/oscillatory words and arbitrary degree. -/
theorem ScalarOSAnalyticInput.quantized_word_linear_growth {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) :
    ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
      ∀ p : PositiveWord PUnit,
        ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial p)‖^2 ≤
          A * ((p.degree + p.degree).factorial : ℝ)^b *
            osGrowthNorm ((p.degree + p.degree)*s)
              (reflectedTestPair timeFlip p.test p.test) := by
  obtain ⟨s,A,b,hs,hA,hb,hbound⟩ := h.linear_growth
  refine ⟨s,A,b,hs,hA,hb,fun p => ?_⟩
  let Q := FormDomain.quantize (schwingerForm F h.reflected)
  have hdiag : inner ℂ (Q (wordPolynomial p)) (Q (wordPolynomial p)) =
      F (p.degree+p.degree) (reflectedLabels p p) (reflectedTestPair timeFlip p.test p.test) := by
    rw [FormDomain.inner_quantize]
    change schwingerPair F (wordPolynomial p) (wordPolynomial p) = _
    simp only [wordPolynomial, schwingerPair, realizePolynomial_single, one_smul, star_star]
    rfl
  have hw := hbound (p.degree+p.degree) (reflectedLabels p p) _
    (reflectedTestPair_collisionFlat p.future p.future)
  rw [← hdiag, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hw
  exact hw


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open ComplexOrder Wick

private theorem support_actual_mode {n : ℕ} (a : Test n) (w : Flat n) :
    tsupport (physicalMode a w : Tuples n → ℂ) ⊆ tsupport (a : Tuples n → ℂ) := by
  rw [show (physicalMode a w : Tuples n → ℂ) = (phase w ∘ flat n) * a from funext (physicalMode_apply a w)]
  exact tsupport_mul_subset_right

/-- Quantitative version of the layout equivalence from the sup norm on
absolute slots to the Euclidean coordinate norm. -/
theorem flat_layout_norm_le (n : ℕ) : ‖(flat n).toContinuousLinearMap‖ ≤ ((n*4:ℕ):ℝ)+1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖flat n x‖ ≤ _
  rw [PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_left (by positivity)).2
  have h (i : Fin n × Fin 4) : ‖flat n x i‖ ≤ ‖x‖ := by
    change ‖x i.1 i.2‖ ≤ _
    exact (PiLp.norm_apply_le (x i.1) i.2).trans (norm_le_pi_norm x i.1)
  calc
    _ ≤ ∑ _i : Fin n × Fin 4, ‖x‖^2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = ((n*4:ℕ):ℝ)*‖x‖^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem actual_mode_jet_envelope {n k : ℕ} (a : Test n) (w : Flat n) (B : ℝ)
    (hD : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples n → ℂ) x‖ ≤ B^j) :
    ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (physicalMode a w : Tuples n → ℂ) x‖ ≤
      (B + 2*Real.pi*‖w‖*((n:ℝ)*4+1))^j := by
  let f := phase w ∘ flat n
  let L := (flat n).toContinuousLinearMap
  let D := 2*Real.pi*‖w‖*((n:ℝ)*4+1)
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hf : ContDiff ℝ ∞ f := (phase_smooth w).comp L.contDiff
  have hjet (j : ℕ) (x : Tuples n) : ‖iteratedFDeriv ℝ j f x‖ ≤ D^j := by
    change ‖iteratedFDeriv ℝ j (phase w ∘ L) x‖ ≤ _
    rw [L.iteratedFDeriv_comp_right (phase_smooth w) x (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    dsimp only [D]
    rw [mul_pow]
    exact mul_le_mul (phase_derivative_le _ _ _) (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [L,Nat.cast_mul,Nat.cast_ofNat] using flat_layout_norm_le n) j)
      (pow_nonneg (norm_nonneg L) _) (by positivity)
  intro j hj x
  have he : (physicalMode a w : Tuples n → ℂ) = fun x => f x*a x := funext (physicalMode_apply a w)
  rw [he]
  apply (norm_iteratedFDeriv_mul_le hf a.smooth' x (by simp)).trans
  change _ ≤ (B+D)^j
  rw [add_comm B D,add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [mul_comm (D^i * B^(j-i)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hjet i x) (hD (j-i) ((Nat.sub_le _ _).trans hj) x)
      (norm_nonneg _) (pow_nonneg hD₀ _)) (by positivity)

/-- A fixed-frequency diagonal vector in the OS Hilbert space of a corrected scalar
Schwinger family, with E0′ controlling its entire squared norm at order 2 n s. -/
theorem corrected_quantized_mode_explicit {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
      ∀ {n : ℕ} (a : Test n) (w : Flat n) (R B : ℝ),
        1 ≤ R → 1 ≤ B → (∀ x ∈ tsupport (a : Tuples n → ℂ), ‖x‖ ≤ R) →
        (∀ j ≤ (n+n)*s, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples n → ℂ) x‖ ≤ B^j) →
        ∀ p : PositiveWord PUnit, ∀ hn : p.degree = n, hn ▸ p.test = physicalMode a w →
          ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial p)‖ ≤
            Real.sqrt (A*((n+n).factorial : ℝ)^b) *
              ((((n+n:ℕ):ℝ)+1)*R*(2*(B+2*Real.pi*‖w‖*((n:ℝ)*4+1))))^(n*s) := by
  obtain ⟨s,A,b,hs,hA,hb,hq⟩ := h.quantized_word_linear_growth
  refine ⟨s,A,b,hs,hA,hb,fun {n} a w R B hR hB hS hjet p hp ht => ?_⟩
  subst n
  have ht' : p.test = physicalMode a w := ht
  let D := B+2*Real.pi*‖w‖*((p.degree:ℝ)*4+1)
  let U := ((((p.degree+p.degree:ℕ):ℝ)+1)*R*(2*D))
  have hD : 1 ≤ D := by
    dsimp [D]
    exact hB.trans (le_add_of_nonneg_right (by positivity))
  have ha : ∀ x ∈ tsupport (physicalMode a w : Tuples p.degree → ℂ), ‖x‖ ≤ R :=
    fun x hx => hS x (support_actual_mode a w hx)
  have hj := actual_mode_jet_envelope a w B hjet
  have hOS : osGrowthNorm ((p.degree+p.degree)*s) (reflectedTestPair timeFlip p.test p.test) ≤
      U^((p.degree+p.degree)*s) := by
    rw [ht',show U = ((((p.degree+p.degree:ℕ):ℝ)+1)*R*(D+D)) by dsimp only [U]; ring]
    exact reflected_pair_growth_envelope _ _ R D D hR hD hD ha ha hj hj
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ Real.sqrt (A*((p.degree+p.degree).factorial : ℝ)^b) *
    U^(p.degree*s) by positivity)).mp
  change _ ≤ (Real.sqrt (A*((p.degree+p.degree).factorial : ℝ)^b) * U^(p.degree*s))^2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
    show (p.degree*s)*2 = (p.degree+p.degree)*s by ring]
  exact (hq p).trans (mul_le_mul_of_nonneg_left hOS (by positivity))


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

/-- Exact degree-dependent budget for a physical mode word. -/
def physicalModeBudget (s n : ℕ) (A b R B : ℝ) : ℝ :=
  Real.sqrt (A*((n+n).factorial:ℝ)^b) *
    ((((n+n:ℕ):ℝ)+1)*R*(2*(B+2*Real.pi*((n:ℝ)*4+1))))^(n*s)

/-- Reuse the calibrated E0′ mode estimate to obtain a uniform all-mode
bound for one actual compact mask, with exponent exactly n*s. -/
theorem quantitative_mode_envelope_from_E0 {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {s : ℕ} {A b : ℝ}
    (hExact : ∀ {n : ℕ} (a : Test n) (w : Flat n) (R B : ℝ),
      1 ≤ R → 1 ≤ B → (∀ x ∈ tsupport (a : Tuples n → ℂ), ‖x‖ ≤ R) →
      (∀ j ≤ (n+n)*s, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples n → ℂ) x‖ ≤ B^j) →
      ∀ p : PositiveWord PUnit, ∀ hn : p.degree = n, hn ▸ p.test = physicalMode a w →
        ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial p)‖ ≤
          Real.sqrt (A*((n+n).factorial : ℝ)^b) *
            ((((n+n:ℕ):ℝ)+1)*R*(2*(B+2*Real.pi*‖w‖*((n:ℝ)*4+1))))^(n*s))
    {n : ℕ} (a : Test n) (ha : tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x})
    (R B : ℝ) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hS : ∀ x ∈ tsupport (a : Tuples n → ℂ), ‖x‖ ≤ R)
    (hD : ∀ j ≤ (n+n)*s, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples n → ℂ) x‖ ≤ B^j) :
    ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (modeWord a ha w))‖ ≤
      physicalModeBudget s n A b R B * (1+‖w‖)^(n*s) := by
  intro w
  have he := hExact a w R B hR hB hS hD (modeWord a ha w) rfl rfl
  let E : ℝ := 2*Real.pi*((n:ℝ)*4+1)
  have hM : B + 2*Real.pi*‖w‖*((n:ℝ)*4+1) ≤ (B+E)*(1+‖w‖) := by
    dsimp only [E]
    nlinarith [Real.pi_pos, norm_nonneg w, mul_nonneg (show 0 ≤ B from by positivity) (norm_nonneg w),
      show 0 ≤ (n:ℝ) from by positivity]
  refine he.trans ((show Real.sqrt (A*((n+n).factorial:ℝ)^b) *
      ((((n+n:ℕ):ℝ)+1)*R*(2*(B+2*Real.pi*‖w‖*((n:ℝ)*4+1))))^(n*s) ≤
        Real.sqrt (A*((n+n).factorial:ℝ)^b) * ((((n+n:ℕ):ℝ)+1)*R*(2*((B+E)*(1+‖w‖))))^(n*s)
      from ?_).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    have h2 : (2:ℝ)* (B + 2*Real.pi*‖w‖*((n:ℝ)*4+1)) ≤ 2*((B+E)*(1+‖w‖)) :=
      mul_le_mul_of_nonneg_left hM (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · change _ ≤ Real.sqrt (A*((n+n).factorial:ℝ)^b) * ((((n+n:ℕ):ℝ)+1)*R*(2*(B+E)))^(n*s) *
      (1+‖w‖)^(n*s)
    have hh : (((n+n:ℕ):ℝ)+1)*R*(2*((B+E)*(1+‖w‖))) =
        ((((n+n:ℕ):ℝ)+1)*R*(2*(B+E)))*(1+‖w‖) := by ring
    simp only [hh,mul_pow,mul_assoc]
    exact le_refl (_ : ℝ)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
