import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualFullR0R1R2R4R5Probe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWNonseparatedSuffixProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWMacroDirectionsProbe

noncomputable section
open Set Filter Complex
open scoped Topology NNReal SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWNonseparatedSuffix OSWPointJetsComplex
open OSWMacroDirections (timelikeFuture)
open BorchersSchwartzProbe

namespace OSWWickCovariantSuffix

def affineTuple (g : Affine4) (n : ℕ) : Tuples n ≃ₜ Tuples n :=
  (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n => g.linear.toContinuousLinearEquiv)).toHomeomorph.trans
    (Homeomorph.addRight (fun _=>g 0))

@[simp] theorem affineTuple_apply (g : Affine4) (n : ℕ) (X : Tuples n) (j : Fin n) :
    affineTuple g n X j=g (X j) := by
  change g.linear (X j)+g 0=g (X j)
  have h := g.map_vadd (0:Euclidean4) (X j)
  simpa only [vadd_eq_add,add_zero] using h.symm

@[simp] theorem affineTuple_symm_apply (g : Affine4) (n : ℕ) (X : Tuples n) (j : Fin n) :
    (affineTuple g n).symm X j=g.symm (X j) := by
  have he := congrFun ((affineTuple g n).apply_symm_apply X) j
  rw [affineTuple_apply] at he
  rw [←he,g.symm_apply_apply]

theorem tsupport_homeo_pull {n : ℕ} (g : Tuples n ≃ₜ Tuples n) (f f' : Test n)
    (hf : ∀ X,f' X=f (g.symm X)) :
    tsupport (f' : Tuples n→ℂ)=g '' tsupport (f : Tuples n→ℂ) := by
  have he : Function.support (f' : Tuples n→ℂ)=g '' Function.support (f : Tuples n→ℂ) := by
    ext x
    rw [Function.mem_support,hf]
    constructor
    · intro hx
      exact ⟨g.symm x,hx,g.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [g.symm_apply_apply,Function.mem_support] using hy
  rw [tsupport,tsupport,he,g.image_closure]

theorem affineGrade_support (g : Affine4) (n : ℕ) (f : Test n) :
    tsupport (affineGrade g n f : Tuples n→ℂ)=affineTuple g n '' tsupport (f : Tuples n→ℂ) := by
  apply tsupport_homeo_pull
  intro X
  rw [affineGrade_apply]
  congr 1
  funext j
  exact (affineTuple_symm_apply g n X j).symm

theorem affineGrade_compact (g : Affine4) (n : ℕ) {f : Test n} (hf : HasCompactSupport (f : Tuples n→ℂ)) :
    HasCompactSupport (affineGrade g n f : Tuples n→ℂ) := by
  change IsCompact (tsupport (affineGrade g n f : Tuples n→ℂ))
  rw [affineGrade_support]
  exact hf.image (affineTuple g n).continuous

theorem permutationTest_compact {n : ℕ} (σ : Equiv.Perm (Fin n)) {f : Test n}
    (hf : HasCompactSupport (f : Tuples n→ℂ)) : HasCompactSupport (permutationTest n σ f : Tuples n→ℂ) := by
  let e := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => Euclidean4) σ).toHomeomorph.symm
  have h : tsupport (permutationTest n σ f : Tuples n→ℂ)=e '' tsupport (f : Tuples n→ℂ) := by
    apply tsupport_homeo_pull
    intro x
    rfl
  change IsCompact (tsupport (permutationTest n σ f : Tuples n→ℂ))
  rw [h]
  exact hf.image e.continuous

theorem affineGrade_perm (g : Affine4) {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Test n) :
    affineGrade g n (permutationTest n σ f)=permutationTest n σ (affineGrade g n f) := by
  ext x
  simp only [affineGrade_apply,permutationTest_apply]

theorem affineGrade_inverse (g : Affine4) {n : ℕ} (f : Test n) :
    affineGrade g n (affineGrade g.symm n f)=f := by
  ext x
  simp only [affineGrade_apply,AffineEquiv.symm_apply_apply]

theorem affineGrade_shift (g : Affine4) {n : ℕ} (a : Tuples n) (f : Test n) :
    affineGrade g n (shiftTest a f)=shiftTest (fun j=>g.linear (a j)) (affineGrade g n f) := by
  ext x
  simp only [affineGrade_apply,shiftTest_apply]
  congr 1
  funext j
  have h := g.symm.map_vadd (x j) (-g.linear (a j))
  rw [vadd_eq_add,vadd_eq_add,map_neg,AffineEquiv.linear_symm,LinearEquiv.symm_apply_apply] at h
  change g.symm (x j)-a j=g.symm (x j-g.linear (a j))
  rw [sub_eq_add_neg,sub_eq_add_neg,add_comm (g.symm (x j)) (-a j),add_comm (x j) (-g.linear (a j))]
  exact h.symm

theorem affineGrade_suffix (g : Affine4) {n m : ℕ} (a : Euclidean4) (f : Test n) :
    affineGrade g n (shiftTest (suffixAt n m a) f)=
      shiftTest (suffixAt n m (g.linear a)) (affineGrade g n f) := by
  rw [affineGrade_shift]
  have he : (fun j=>g.linear (suffixAt n m a j))=suffixAt n m (g.linear a) := by
    funext j
    by_cases h : m ≤ j.val <;> simp [suffixAt,h]
  rw [he]

theorem affineGrade_uniform_translation (g : Affine4) {n : ℕ} (a : Euclidean4) (f : Test n) :
    affineGrade g n (translationTest n a f)=translationTest n (g.linear a) (affineGrade g n f) := by
  have hf : translationTest n a f=shiftTest (fun _=>-a) f := by
    ext x
    simp only [shiftTest_apply,translationTest_apply]
    congr 1
    funext j
    change x j+a=x j-(-a)
    simp
  rw [hf,affineGrade_shift]
  ext x
  simp only [shiftTest_apply,affineGrade_apply,translationTest_apply]
  congr 1
  funext j
  change g.symm (x j-g.linear (-a))=g.symm (x j+g.linear a)
  rw [map_neg,sub_neg_eq_add]

private theorem timeVector_scalar (t : ℝ) :
    timeVector t=t • WightmanLightConeProbe.point 1 0 := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [WightmanLightConeProbe.point,timeVector,EuclideanSpace.single]
  · simp [WightmanLightConeProbe.point,timeVector,EuclideanSpace.single]

/-- The actual joint suffix uniqueness holds in any future timelike direction,
by covariance of this same boundary and a change to its rest frame. -/
theorem actual_Wick_joint_timelike_suffix_line_unique {F W : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) (G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W)
    (hSame : G.timeAction=intrinsicPhysicalTime h.reflectedTimeData) (hInv : WInvariant W)
    {n m : ℕ} (hm : m ≤ n) (v : Euclidean4) (hv : v∈timelikeFuture)
    (f g : Test n) (hf : HasCompactSupport (f : Tuples n→ℂ)) (hg : HasCompactSupport (g : Tuples n→ℂ))
    (hL : ∀ᶠ t : ℝ in 𝓝 0,
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (t • v)) f)=
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (t • v)) g)) :
    ∀ t : ℝ,W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (t • v)) f)=
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (t • v)) g) := by
  obtain ⟨u,hu,s,a,ha,hv⟩ := OSWProperLorentzGeneration.future_timelike_as_boosted_time v hv.1 hv.2
  let B := properBoost u hu (Real.exp s) (Real.exp_pos s)
  have hB (t : ℝ) : (B : Affine4).linear (timeVector t)=(t/a) • v := by
    rw [timeVector_scalar,hv,map_smul,smul_smul,div_mul_cancel₀ _ ha.ne']
    rfl
  let C (p : Test n) := affineGrade (B : Affine4).symm n p
  have hC (p : Test n) (t : ℝ) :
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (timeVector t)) (C p))=
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m ((t/a) • v)) p) := by
    rw [←hInv B n (shiftTest (suffixAt n m (timeVector t)) (C p))]
    rw [affineGrade_suffix,hB]
    change W n (fun _=>PUnit.unit) (shiftTest _ (affineGrade (B:Affine4) n
      (affineGrade (B:Affine4).symm n p)))=_
    rw [affineGrade_inverse]
  have hF : Tendsto (fun t : ℝ=>t/a) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_div] using (continuous_id.div_const a).tendsto 0
  have hLoc : ∀ᶠ t : ℝ in 𝓝 0,
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (timeVector t)) (C f))=
      W n (fun _=>PUnit.unit) (shiftTest (suffixAt n m (timeVector t)) (C g)) := by
    filter_upwards [hF.eventually hL] with t ht
    rw [hC,hC]
    exact ht
  have hz := actual_Wick_joint_suffix_line_unique h G hSame hm (C f) (C g)
    (affineGrade_compact _ _ hf) (affineGrade_compact _ _ hg) hLoc
  intro t
  have hp := hz (t*a)
  rw [hC,hC,mul_div_cancel_right₀ _ ha.ne'] at hp
  exact hp

#print axioms actual_Wick_joint_timelike_suffix_line_unique
end OSWWickCovariantSuffix
