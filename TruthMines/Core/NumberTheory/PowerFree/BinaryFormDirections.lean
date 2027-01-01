module

public import TruthMines.Core.NumberTheory.PowerFree.BinaryFormMetrics
public import TruthMines.Core.NumberTheory.PowerFree.MomentBounds
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.FieldSimp

/-!
# Real small-value directions of binary forms

The finite family of real transverse directions for a separable polynomial
at its degree or one degree higher. The simple finite roots and the possible
single root at infinity give the original compactness estimate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.PowerFree.BinaryForms

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

abbrev Direction := Option ℝ

def transverse (r : Direction) (z : ℝ × ℝ) :=
  match r with
  | none => z.2
  | some t => z.1 - t*z.2

lemma transverse_scale (r : Direction) (a : ℝ) (z : ℝ × ℝ) :
    transverse r (a • z) = a * transverse r z := by
  cases r <;> simp [transverse]
  ring

variable {F : ℤ[X]} {n : ℕ} {u : ℝ × ℝ}

private lemma near_factor {g : ℝ × ℝ → ℝ} (r : Direction) (h : ContinuousAt g u)
    (hu : g u ≠ 0) (he : ∀ᶠ z in 𝓝 u, poly F n z = transverse r z * g z) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 u, |transverse r z| ≤ K * |poly F n z| := by
  have hp := half_pos (abs_pos.mpr hu)
  refine ⟨(|g u|/2)⁻¹,by positivity,?_⟩
  filter_upwards [he,continuousAt_const.eventually_lt h.abs
    (show |g u|/2 < |g u| from half_lt_self (abs_pos.mpr hu))] with z hz ht
  rw [hz,abs_mul,le_inv_mul_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_left ht.le (abs_nonneg _)

lemma simple_real (hf : Simple F) : (F.map (Int.castRingHom ℝ)).Separable := by
  have h := Polynomial.Separable.map (f := Rat.castHom ℝ) hf
  rwa [Polynomial.map_map,RingHom.ext_int ((Rat.castHom ℝ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℝ)] at h

private lemma finite_direction (hf : Simple F) (hn : F.natDegree ≤ n) (hn' : 0 < n)
    (hb : u.2 ≠ 0) (hu : poly F n u = 0) :
    ∃ (r : Direction) (K : ℝ), 0 < K ∧
      ∀ᶠ z in 𝓝 u, |transverse r z| ≤ K * |poly F n z| := by
  let t := u.1/u.2
  rw [poly,bin_eval hn _ hb] at hu
  have hr : (F.map (Int.castRingHom ℝ)).IsRoot t :=
    (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ hb)
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr hr
  have hp : P.eval t ≠ 0 := by
    intro he
    apply not_isUnit_X_sub_C t
    apply (simple_real hf).squarefree
    rw [hP]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr he)
  let g (z : ℝ × ℝ) := z.2^(n-1) * P.eval (z.1/z.2)
  have hc : ContinuousAt g u := (continuous_snd.continuousAt.pow _).mul
    (P.continuousAt.comp (continuous_fst.continuousAt.div continuous_snd.continuousAt hb))
  refine ⟨some t,near_factor (some t) hc (mul_ne_zero (pow_ne_zero _ hb) hp) ?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually_ne hb] with z hz
  rw [poly,bin_eval hn _ hz,hP,eval_mul,eval_sub,eval_X,eval_C]
  change z.2^n * _ = (z.1 - t*z.2) * (z.2^(n-1)*_)
  rw [show z.2^n = z.2^(n-1)*z.2 by rw [← pow_succ,Nat.sub_add_cancel hn']]
  field_simp

private lemma near_direction (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (hn' : 0 < n) (hs : u ∈ Metric.sphere (0 : ℝ × ℝ) 1) :
    ∃ (r : Direction) (K : ℝ), 0 < K ∧
      ∀ᶠ z in 𝓝 u, |transverse r z| ≤ K * |poly F n z| := by
  by_cases hz : poly F n u = 0
  · by_cases hb : u.2 = 0
    · have ha : u.1 ≠ 0 := by
        intro he
        have h₀ : u = 0 := Prod.ext he hb
        simp [h₀] at hs
      have hl : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
        intro he
        exact (simple_real hf).ne_zero (by rw [he,Polynomial.map_zero]))
      have hd : poly F F.natDegree u ≠ 0 := by
        rw [poly,hb,bin_zero,coeff_natDegree]
        exact mul_ne_zero (by exact_mod_cast hl) (pow_ne_zero _ ha)
      have he : n = F.natDegree+1 := by
        by_contra h
        exact hd (by rwa [← show n = F.natDegree by omega])
      refine ⟨none,near_factor none (continuous_poly F _).continuousAt hd ?_⟩
      filter_upwards with z
      by_cases h : z.2 = 0
      · simp [poly,h,bin_zero,transverse,coeff_eq_zero_of_natDegree_lt (show F.natDegree < n by omega)]
      rw [poly,poly,bin_eval hn _ h,bin_eval le_rfl _ h,he,pow_succ]
      change _ = z.2 * _
      ring
    exact finite_direction hf hn hn' hb hz
  let K := (|u.2|+1)/|poly F n u|
  have hp := abs_pos.mpr hz
  refine ⟨none,K,by unfold K; positivity,?_⟩
  have hl : |u.2| < K * |poly F n u| := by
    unfold K
    rw [div_mul_cancel₀ _ hp.ne']
    linarith
  exact (continuous_snd.continuousAt.abs.eventually_lt
    (continuousAt_const.mul (continuous_poly F n).continuousAt.abs) hl).mono (fun _ h => h.le)

theorem directions (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (hn' : 0 < n) :
    ∃ (S : Finset Direction) (K : ℝ), 0 < K ∧ ∀ z ∈ Metric.sphere (0 : ℝ × ℝ) 1,
      ∃ r ∈ S, |transverse r z| ≤ K * |poly F n z| := by
  apply (isCompact_sphere _ _).induction_on (p := fun s =>
    ∃ (S : Finset Direction) (K : ℝ), 0 < K ∧ ∀ z ∈ s,
      ∃ r ∈ S, |transverse r z| ≤ K * |poly F n z|)
  · exact ⟨∅,1,zero_lt_one,by simp⟩
  · rintro s t h ⟨S,K,hK,hs⟩
    exact ⟨S,K,hK,fun z hz => hs z (h hz)⟩
  · rintro s t ⟨S,K,hK,hs⟩ ⟨T,L,hL,ht⟩
    refine ⟨S ∪ T,max K L,lt_max_of_lt_left hK,?_⟩
    rintro z (h|h)
    · obtain ⟨r,hr,he⟩ := hs z h
      exact ⟨r,mem_union_left _ hr,he.trans (mul_le_mul_of_nonneg_right
        (le_max_left ..) (abs_nonneg _))⟩
    obtain ⟨r,hr,he⟩ := ht z h
    exact ⟨r,mem_union_right _ hr,he.trans (mul_le_mul_of_nonneg_right
      (le_max_right ..) (abs_nonneg _))⟩
  intro z hz
  obtain ⟨r,K,hK,h⟩ := near_direction hf hn hu hn' hz
  exact ⟨_,mem_nhdsWithin_of_mem_nhds h,{r},K,hK,fun _ he => ⟨r,mem_singleton_self _,he⟩⟩

end TruthMines.Core.NumberTheory.PowerFree.BinaryForms
