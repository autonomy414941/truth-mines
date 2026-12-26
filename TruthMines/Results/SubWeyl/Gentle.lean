module

public import TruthMines.Results.SubWeyl.Osc
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# The inactive Fourier transform

We prove uniform bounds for all fixed derivatives and arbitrary
polynomial decay with subpower constants. Only the spatial weight
of the discarded remainder will have to be summed over a lattice.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real MeasureTheory
open scoped FourierTransform ContDiff

variable {L : Scale} {f : Window}

theorem Scale.Upper.pow {r : ℕ → ℝ} (h : L.Upper r 0) (hp : ∀ᶠ i in L.F, 0 ≤ r i)
    (k : ℕ) : L.Upper (fun i => (r i)^k) 0 := by
  induction k with
  | zero => simpa using L.upper_const 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.product h (hp.mono fun i hi => pow_nonneg hi k) hp

theorem compact_l1 {f : ℝ → ℂ} {C R : ℝ} (hr : 0 ≤ R)
    (hs : ∀ x, f x ≠ 0 → |x| ≤ R) (he : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, ‖f x‖) ≤ C*(2*R) := by
  have ht : ∀ x ∉ Icc (-R) R, ‖f x‖ = 0 := by
    intro x hx
    rw [norm_eq_zero]
    exact Classical.byContradiction fun hn => hx (abs_le.mp (hs x hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ht]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  have h := norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := Icc (-R) R) (f := fun x => ‖f x‖) (C := C) isCompact_Icc.measure_lt_top
    (fun x _ => by rw [norm_norm]; exact he x)
  rwa [Real.volume_real_Icc,show R - -R = 2*R by ring,max_eq_left (by positivity)] at h

theorem Light.mass (hf : Light L f) :
    L.Upper (fun i => ∫ x, ‖f i x‖) 0 := by
  obtain ⟨D,hd⟩ := hf.radius
  obtain ⟨C,hc⟩ := hf.toSymbolOn.value
  have hp := D.nonneg.mono fun i e => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) e
  apply (C.rate.product (D.rate.const_mul 2 (by norm_num)) C.nonneg hp).mono
  filter_upwards [hd,hc,D.nonneg] with i di ci ni
  exact compact_l1 ni (fun x hx => di _ (subset_tsupport _ hx)) (fun x => ci _ trivial)

theorem Smooth.jet_smooth {f : ℝ → ℂ} (hf : Smooth f) (k : ℕ) : Smooth (iteratedDeriv k f) := by
  refine ⟨SubWeyl.jet_smooth hf.1 _,?_⟩
  induction k with
  | zero => simpa using hf.2
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem Smooth.int {f : ℝ → ℂ} (hf : Smooth f) : Integrable f :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

def hat (f : Window) : Window := fun n => 𝓕 (f n)

theorem Light.tail (hf : Light L f) (k : ℕ) :
    ∃ C : Budget L, ∀ᶠ i in L.F, ∀ x : ℝ, |x|^k * ‖hat f i x‖ ≤ C i := by
  have h := hf.mass.add ((hf.jet_light k).mass.const_mul ((2*π)^k)⁻¹ (by positivity))
  refine ⟨Budget.ofUpper h,?_⟩
  filter_upwards [(hf.base 0).2] with i hi x
  have he := one_add_pow_mul_norm_fourier_le (n := k) (hi.1.of_le (by simp))
    (fun j _ => (hi.jet_smooth j).int) x
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg _)).trans (he.trans (Budget.le h _))

def moment (f : Window) (k : ℕ) : Window :=
  fun i x => (-2 * (π : ℂ) * Complex.I * x)^k • f i x

theorem Light.moment_mass (hf : Light L f) (k : ℕ) :
    L.Upper (fun i => ∫ x, ‖moment f k i x‖) 0 := by
  obtain ⟨D,hd⟩ := hf.radius
  obtain ⟨C,hc⟩ := hf.toSymbolOn.value
  let K := ‖-2 * (π : ℂ) * Complex.I‖
  have hh := D.rate.const_mul K (norm_nonneg _)
  have hp := D.nonneg.mono fun i e => mul_nonneg (show 0 ≤ K from norm_nonneg _) e
  have hs := (hh.pow hp k).product C.rate (hp.mono fun i e => pow_nonneg e _) C.nonneg
  have ho := D.rate.const_mul 2 (by norm_num)
  apply (hs.product ho (by
    filter_upwards [hp,C.nonneg] with i hi ci using mul_nonneg (pow_nonneg hi _) ci)
    (D.nonneg.mono fun i e => mul_nonneg (by norm_num) e)).mono
  filter_upwards [hc,hd,C.nonneg,D.nonneg,hp] with i ci di cn dn pn
  apply compact_l1 dn
  · intro x hx
    exact di _ (subset_tsupport _ (show f i x ≠ 0 from fun he => hx (by simp [moment,he])))
  · intro x
    by_cases hx : f i x = 0
    · simp only [moment,hx,smul_zero,norm_zero]
      exact mul_nonneg (pow_nonneg pn _) cn
    rw [moment,norm_smul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (di _ (subset_tsupport _ hx)) (norm_nonneg _)) k)
      (ci x trivial) (norm_nonneg _) (pow_nonneg pn k)

theorem Light.hat_symbol (hf : Light L f) : SymbolOn L univ (hat f) := by
  refine ⟨?_,?_⟩
  · filter_upwards [(hf.base 0).2] with i hi
    let g := hi.2.toSchwartzMap hi.1
    rw [hat,show f i = (g : ℝ → ℂ) from rfl,← SchwartzMap.fourier_coe]
    exact (𝓕 g).smooth _
  intro k
  have h := hf.moment_mass k
  refine ⟨Budget.ofUpper h,?_⟩
  filter_upwards [(hf.base 0).2] with i hi x _
  have hm : ∀ j : ℕ, (j : ℕ∞) ≤ ⊤ → Integrable (fun t : ℝ => t^j • f i t) := by
    intro j _
    exact ((continuous_id.pow j).smul hi.1.continuous).integrable_of_hasCompactSupport
      hi.2.smul_left
  rw [jet,hat,Real.iteratedDeriv_fourier hm le_top]
  exact (Real.norm_fourier_le_integral_norm _ _).trans (Budget.le h i)

end TruthMines.Results.SubWeyl
