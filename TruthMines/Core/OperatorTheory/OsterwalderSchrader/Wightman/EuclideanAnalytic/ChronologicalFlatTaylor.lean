module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalRamp
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Weighted Taylor flatness along actual rays and reciprocal time-gap decay. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology SchwartzMap BigOperators ContDiff NNReal ENNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor
open Set
open scoped Topology SchwartzMap ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def weightedJetBudget (f : 𝓢(E,ℂ)) (p j : ℕ) : ℝ :=
  (2:ℝ)^p * (Finset.Iic (p,j)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f

private theorem weightedJetBudget_nonneg (f : 𝓢(E,ℂ)) (p j : ℕ) :
    0 ≤ weightedJetBudget f p j := by
  unfold weightedJetBudget
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

private theorem weightedJetBound (f : 𝓢(E,ℂ)) (p j : ℕ) (x : E) :
    (1+‖x‖)^p*‖iteratedFDeriv ℝ j f x‖ ≤ weightedJetBudget f p j :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p,j)) le_rfl le_rfl f x

def ray (f : 𝓢(E,ℂ)) (c v : E) (t : ℝ) : ℂ := f (c+t • v)

private theorem ray_iteratedDeriv (f : 𝓢(E,ℂ)) (c v : E) (t : ℝ) (j : ℕ) :
    iteratedDeriv j (ray f c v) t = iteratedFDeriv ℝ j f (c+t • v) (fun _ : Fin j => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : E → ℂ := fun z => f (z+c)
  have hg : ContDiff ℝ ∞ g := f.smooth'.comp (contDiff_id.add contDiff_const)
  have he : ray f c v = g ∘ L := by
    funext x
    change f (c+x • v) = f (x • v+c)
    rw [add_comm]
  rw [he,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hg t (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,g,iteratedFDeriv_comp_add_right,
    L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
  rw [add_comm (t • v) c]

private theorem ray_smooth (f : 𝓢(E,ℂ)) (c v : E) : ContDiff ℝ ∞ (ray f c v) := by
  have hl : ContDiff ℝ ∞ (fun t : ℝ => c+t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact f.smooth'.comp hl

private theorem ray_jet_norm_le (f : 𝓢(E,ℂ)) (c v : E) (t : ℝ) (j : ℕ) (hv : ‖v‖ ≤ 1) :
    ‖iteratedDeriv j (ray f c v) t‖ ≤ ‖iteratedFDeriv ℝ j f (c+t • v)‖ := by
  rw [ray_iteratedDeriv]
  refine ((iteratedFDeriv ℝ j f (c+t • v)).le_opNorm _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) hv

/-- A flat Schwartz test vanishes to any prescribed power of its
distance from a unit-speed excluded plane, with arbitrary polynomial
decay simultaneously. This is the actual fixed-test integrability
input for removing the ordered time ramp in OS II. -/
theorem weighted_flat_ray (f : 𝓢(E,ℂ)) (p q : ℕ) (c v : E) (hv : ‖v‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hf : ∀ j ≤ q, iteratedFDeriv ℝ j f c = 0) :
    (1+‖c+t • v‖)^p * ‖f (c+t • v)‖ ≤
      (2:ℝ)^p * weightedJetBudget f p (q+1) * t^(q+1) := by
  let r := ray f c v
  let N := (1+‖c+t • v‖)^p
  let M := (2:ℝ)^p * weightedJetBudget f p (q+1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 ≤ M := mul_nonneg (by positivity) (weightedJetBudget_nonneg f p (q+1))
  have hr := ray_smooth f c v
  have hrD (j : ℕ) (u : ℝ) : ContDiffAt ℝ j r u := (hr.of_le (by simp)).contDiffAt
  have hZero (j : ℕ) (hj : j≤q) : iteratedDerivWithin j r (Icc 0 t) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht.1) (hrD _ _) (left_mem_Icc.mpr ht.1.le)]
    change iteratedDeriv j (ray f c v) 0 = 0
    rw [ray_iteratedDeriv,zero_smul,add_zero,hf j hj]
    rfl
  have hTaylor : taylorWithinEval r q (Icc 0 t) 0 t = 0 := by
    have hAll : ∀ j≤q, taylorWithinEval r j (Icc 0 t) 0 t = 0 := by
      intro j hj
      induction j with
      | zero => simpa using hZero 0 (Nat.zero_le _)
      | succ j ih =>
        rw [taylorWithinEval_succ,ih (by omega),hZero _ hj,smul_zero,add_zero]
    exact hAll q le_rfl
  have hwithin (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :
      ‖iteratedDerivWithin (q+1) r (Icc 0 t) u‖ ≤ M/N := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht.1) (hrD _ _) hu]
    apply (ray_jet_norm_le f c v u (q+1) hv).trans
    apply (le_div_iff₀ hN).2
    have hNorm : ‖c+t • v‖ ≤ ‖c+u • v‖+1 := by
      have he : c+t • v = (t-u) • v + (c+u • v) := by rw [sub_smul]; abel
      rw [he]
      refine (norm_add_le _ _).trans ?_
      have hV : ‖(t-u) • v‖ ≤ 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr hu.2) hv).trans (by linarith [ht.2,hu.1])
      linarith
    have hd : N ≤ (2:ℝ)^p*(1+‖c+u • v‖)^p := by
      dsimp only [N]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (c+u • v)]) _
    have h := weightedJetBound f p (q+1) (c+u • v)
    calc
      _ ≤ ‖iteratedFDeriv ℝ (q+1) f (c+u • v)‖ *((2:ℝ)^p*(1+‖c+u • v‖)^p) :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = (2:ℝ)^p*((1+‖c+u • v‖)^p*‖iteratedFDeriv ℝ (q+1) f (c+u • v)‖) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left h (by positivity)
  have hrc : ContDiffOn ℝ (q+1) r (Icc 0 t) := (hr.of_le (by simp)).contDiffOn
  have hR := taylor_mean_remainder_bound ht.1.le hrc (right_mem_Icc.mpr ht.1.le) hwithin
  simp only [hTaylor,sub_zero] at hR
  have hS : 1 ≤ (q.factorial:ℝ) := by exact_mod_cast (Nat.factorial_pos q)
  have hR' : ‖r t‖ ≤ (M/N)*t^(q+1) := hR.trans (div_le_self (mul_nonneg (div_nonneg hM hN.le) (pow_nonneg ht.1.le _)) hS)
  have hh := mul_le_mul_of_nonneg_left hR' hN.le
  change N * ‖r t‖ ≤ M*t^(q+1)
  refine hh.trans_eq ?_
  field_simp [hN.ne']

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor
open Set
open scoped SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- Every one of the actual chronological adjacent gaps can be used
as the flatness parameter. In particular the closest gap gives the
required arbitrary-order pointwise vanishing without needing a
Schwartz convergence theorem for multiplicative boundary cutoffs. -/
theorem chronological_flat_weighted_gap {k : ℕ} (f : Test (k+1)) (hf : ChronologicalFlat f) (p q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) →
      ∀ i : Fin k, (1+‖x‖)^p*‖f x‖ ≤ M * (min 1 (x i.succ 0-x i.castSucc 0))^(q+1) := by
  let M₁ := (2:ℝ)^p*weightedJetBudget f p (q+1)
  let M₀ := weightedJetBudget f p 0
  have hM₁ : 0 ≤ M₁ := mul_nonneg (by positivity) (weightedJetBudget_nonneg f p (q+1))
  have hM₀ : 0 ≤ M₀ := weightedJetBudget_nonneg f p 0
  refine ⟨M₁+M₀,add_nonneg hM₁ hM₀,?_⟩
  intro x hx i
  let t := x i.succ 0-x i.castSucc 0
  have ht : 0<t := sub_pos.mpr (hx (by change i.val < i.val+1; omega))
  change _ ≤ (M₁+M₀) * (min 1 t)^(q+1)
  by_cases hlarge : 1 ≤ t
  · have h := weightedJetBound f p 0 x
    rw [min_eq_left hlarge,one_pow,mul_one]
    exact (by simpa only [norm_iteratedFDeriv_zero] using h : (1+‖x‖)^p*‖f x‖ ≤ M₀).trans
      (le_add_of_nonneg_left hM₁)
  · have hsmall : t ≤ 1 := (lt_of_not_ge hlarge).le
    rw [min_eq_right hsmall]
    let v : Fin (k+1) → Euclidean4 := Function.update 0 i.succ (timeVector 1)
    have hi : i.castSucc ≠ i.succ := by
      intro h
      have hh := congrArg Fin.val h
      change i.val = i.val + 1 at hh
      omega
    have hVi : v i.succ = timeVector 1 := Function.update_self _ _ _
    have hVj : v i.castSucc = 0 := Function.update_of_ne hi _ _
    have hV : ‖v‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro j
      by_cases h : j = i.succ
      · subst j
        rw [hVi,timeVector_norm]
        norm_num
      · change ‖Function.update (0 : Fin (k+1) → Euclidean4) i.succ (timeVector 1) j‖ ≤ 1
        rw [Function.update_of_ne h]
        simp
    let c := x-t • v
    have hC : ¬ StrictMono (fun j => c j 0) := by
      intro hc
      have h := hc (show i.castSucc < i.succ from by change i.val < i.val+1; omega)
      change x i.castSucc 0-t*(v i.castSucc 0) < x i.succ 0-t*(v i.succ 0) at h
      rw [hVi,hVj] at h
      have ht1 : timeVector 1 0 = 1 := by simp [timeVector,EuclideanSpace.single]
      rw [ht1] at h
      dsimp [t] at h
      simp only [PiLp.zero_apply,mul_zero,mul_one,sub_zero] at h
      linarith
    have hBack : c+t • v = x := by dsimp [c]; abel
    have h₁ := weighted_flat_ray f p q c v hV (t := t) ⟨ht,hsmall⟩
      (fun j _ => (hf c hC).2 j)
    rw [hBack] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM₀) (pow_nonneg ht.le _))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor
open Set
open scoped SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- The true reciprocal-time singularity of the real OS estimate is
uniformly cancelled by each fixed chronological-flat test, with
arbitrary remaining Schwartz decay. The uniformity is for the
actual additive time ramp, including its zero limit. -/
theorem chronological_flat_reciprocal_growth {k : ℕ} (f : Test (k+1))
    (hf : ChronologicalFlat f) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) →
      ∀ e : ℝ, 0 ≤ e →
      (1+‖x‖)^p *
        (1+∑ i : Fin k, (x i.succ 0-x i.castSucc 0+e)⁻¹)^q * ‖f x‖ ≤ C := by
  obtain ⟨M,hM,hflat⟩ := chronological_flat_weighted_gap f hf p q
  let M₀ := weightedJetBudget f p 0
  let C := ((k:ℝ)+1)^q*(M+M₀)
  have hM₀ : 0 ≤ M₀ := weightedJetBudget_nonneg f p 0
  refine ⟨C,mul_nonneg (by positivity) (add_nonneg hM hM₀),fun x hx e he => ?_⟩
  by_cases hk : k = 0
  · subst k
    have h0 : (1+‖x‖)^p*‖f x‖ ≤ M₀ := by
      simpa only [norm_iteratedFDeriv_zero] using weightedJetBound f p 0 x
    simpa only [Fin.sum_univ_zero,add_zero,pow_one,one_pow,mul_one,Nat.cast_zero,zero_add,one_mul,C]
      using h0.trans (le_add_of_nonneg_left hM)
  · let g (i : Fin k) := x i.succ 0-x i.castSucc 0
    let δ (i : Fin k) := min 1 (g i)
    have hg (i : Fin k) : 0 < g i := sub_pos.mpr (hx (by change i.val < i.val+1; omega))
    have hδ (i : Fin k) : 0 < δ i := lt_min one_pos (hg i)
    have hFin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,Nat.pos_of_ne_zero hk⟩,Finset.mem_univ _⟩
    obtain ⟨j,hj,hmin⟩ := (Finset.univ : Finset (Fin k)).exists_min_image δ hFin
    let d := δ j
    have hd : 0 < d := hδ j
    have hd1 : d ≤ 1 := min_le_left _ _
    have hInv i : (g i+e)⁻¹ ≤ d⁻¹ :=
      inv_anti₀ hd ((hmin i (Finset.mem_univ i)).trans ((min_le_right _ _).trans (le_add_of_nonneg_right he)))
    let Q := 1+∑ i : Fin k, (g i+e)⁻¹
    let V := (1+‖x‖)^p*‖f x‖
    have hQ0 : 0 ≤ Q := by
      apply add_nonneg zero_le_one
      exact Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (add_nonneg (hg i).le he))
    have hQ : Q ≤ ((k:ℝ)+1)*d⁻¹ := by
      have hS : (∑ i : Fin k, (g i+e)⁻¹) ≤ (k:ℝ)*d⁻¹ := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hInv i))
      have hI : 1 ≤ d⁻¹ := (one_le_inv_iff₀.2 ⟨hd,hd1⟩)
      dsimp [Q]
      linarith
    have hV : V ≤ M*d^(q+1) := hflat x hx j
    have hv0 : 0 ≤ V := by dsimp [V]; positivity
    change (1+‖x‖)^p*Q^q*‖f x‖ ≤ C
    rw [mul_right_comm]
    change V*Q^q ≤ C
    calc
      _ ≤ (M*d^(q+1))*(((k:ℝ)+1)*d⁻¹)^q :=
        mul_le_mul hV (pow_le_pow_left₀ hQ0 hQ _) (pow_nonneg hQ0 _) (mul_nonneg hM (pow_nonneg hd.le _))
      _ = ((k:ℝ)+1)^q*(M*d) := by
        rw [mul_pow,inv_pow,pow_succ]
        field_simp [hd.ne']
      _ ≤ C := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_of_le_one_right hM hd1).trans (le_add_of_nonneg_right hM₀)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor
