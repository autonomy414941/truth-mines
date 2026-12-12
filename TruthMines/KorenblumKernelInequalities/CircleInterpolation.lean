module

public import TruthMines.KorenblumKernelInequalities.KernelImplication
public import TruthMines.KorenblumKernelInequalities.Stieltjes
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# The full interval of sharp circle weights is interpolable

Separation in the product topology allows passage from all signed
sequences to a simultaneous pointwise approximation on the entire grid.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.KorenblumKernelInequalities

variable {c t : ℝ}

private lemma phi_lt_one (hc : 0 < c) (hc1 : c < 1) (ha : 0 < t) (ha1 : t < 1) :
    phi c t < 1 := by
  have hstep (i : ℕ) : partialPhi c t (i+1) ≤ partialPhi c t i := by
    have h : chi (t * (c^2)^i) ≤ 1 := by
      unfold chi
      rw [div_le_iff₀ (by positivity)]
      linarith [show 0 < t * (c^2)^i by positivity]
    simpa only [partialPhi, Finset.prod_range_succ, mul_one] using
      mul_le_mul_of_nonneg_left h (partialPhi_pos hc hc1 ha.le ha1 i).le
  apply lt_of_le_of_lt (le_of_tendsto (phi_limit hc hc1 ha.le ha1).1
    (eventually_atTop.2 ⟨1, fun n hn => antitone_nat_of_succ_le hstep hn⟩))
  simp only [partialPhi, Finset.prod_range_one, pow_zero, mul_one, chi]
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma beta_bounds (hc : 0 < c) (hc1 : c < 1) (ht : c^2 < t) (ht1 : t < 1) :
    0 < beta c t ∧ beta c t < 1 := by
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  have hu : 0 < c^2/t := by positivity
  have hu1 := (div_lt_one ht0).mpr ht
  have hp := sigma_pos hc hc1 ht ht1
  have h : sigma c t < 1 := by
    have hp₁ := (phi_limit hc hc1 hc.le hc1).2
    have hp₂ := (phi_limit hc hc1 ht0.le ht1).2
    have hl := phi_lt_one hc hc1 hc hc1
    have hs : phi c c ^ 2 < 1 := by nlinarith
    have hmul {x y : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hy1 : y < 1) : x * y < 1 :=
      (mul_le_of_le_one_right hx hy1.le).trans_lt hx1
    exact hmul (by positivity) (hmul (by positivity) hs (phi_lt_one hc hc1 ht0 ht1))
      (phi_lt_one hc hc1 hu hu1)
  unfold beta
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

def grid (c : ℝ) (k : ℕ) : ℝ := ((c^2)^k)⁻¹

lemma grid_pos (hc : 0 < c) (k : ℕ) : 0 < grid c k := by unfold grid; positivity

def mixtures (c : ℝ) : Set (ℕ → ℝ) := {x | ∃ f, Stieltjes f ∧ x = f ∘ grid c}

lemma mixtures_convex (c : ℝ) : Convex ℝ (mixtures c) := by
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b ha hb _
  exact ⟨_, (hf.scale ha).add (hg.scale hb), rfl⟩

lemma hardy_grid (hc : 0 < c) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    hardy c s k = (1 + s) * (1 / (1 + s * grid c k)) := by
  unfold hardy grid
  field_simp

private lemma dual_sum (L : (ℕ → ℝ) →L[ℝ] ℝ) (x : ℕ → ℝ) :
    HasSum (fun k => L (Pi.single k 1) * x k) (L x) := by
  have h : HasSum (fun k => x k • (Pi.single k 1 : ℕ → ℝ)) x := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with s hs
    exact (ite_eq_left (hs (Finset.mem_singleton_self i))).symm
  simpa only [map_smul, smul_eq_mul, mul_comm] using L.hasSum h

private lemma dual_kernels (hc : 0 < c) (L : (ℕ → ℝ) →L[ℝ] ℝ) (u : ℝ)
    (hu : ∀ x ∈ mixtures c, u < L x) : KernelTests c (fun k => L (Pi.single k 1)) := by
  intro s hs
  rw [(dual_sum L (hardy c s)).tsum_eq]
  have hm (a : ℝ) (ha : 0 ≤ a) : a • hardy c s ∈ mixtures c := by
    refine ⟨_, ((Stieltjes.atom hs).scale (by positivity : 0 ≤ 1+s)).scale ha, ?_⟩
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, hardy_grid hc hs, Function.comp_apply]
  have hu0 := hu _ (hm 0 le_rfl)
  rw [zero_smul, map_zero] at hu0
  by_contra! hn
  have hh := hu _ (hm (u / L (hardy c s)) (div_nonneg_of_nonpos hu0.le hn.le))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at hh
  exact (lt_irrefl u) hh

/-- Independent choices throughout the sharp interval are pointwise limits
of positive kernel mixtures. -/
theorem circle_interpolation (hc : 0 < c) (hc1 : c < 1)
    (ht : c^2 < t) (ht1 : t < 1) {x : ℕ → ℝ}
    (hlo : ∀ k, beta c t * t^k ≤ x k) (hhi : ∀ k, x k ≤ t^k) :
    x ∈ closure (mixtures c) := by
  by_contra hx
  obtain ⟨L, u, hxu, hu⟩ := geometric_hahn_banach_point_closed
    (mixtures_convex c).closure isClosed_closure hx
  have hl (y) (hy : y ∈ mixtures c) := hu y (subset_closure hy)
  let d := fun k => L (Pi.single k 1)
  have hk : KernelTests c d := dual_kernels hc L u hl
  have hsum (y : ℕ → ℝ) : HasSum (fun k => d k * y k) (L y) := dual_sum L y
  have h := kernel_implies_sharp_circle hc hc1 ht ht1 (hsum (fun k => t^k)).summable hk
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  have hs : Summable (fun k => |d k| * t^k) := by
    simpa only [abs_mul, abs_pow, abs_of_pos ht0] using (hsum (fun k => t^k)).summable.abs
  have hp : Summable (fun k => max (d k) 0 * t^k) :=
    hs.of_nonneg_of_le (fun k => by positivity)
      (fun k => mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (by positivity))
  have hn : Summable (fun k => max (-d k) 0 * t^k) :=
    hs.of_nonneg_of_le (fun k => by positivity)
      (fun k => mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (by positivity))
  have hL : 0 ≤ L x := by
    rw [← (hsum x).tsum_eq]
    replace h := sub_nonneg.mpr h
    rw [← tsum_mul_left, ← (hp.mul_left _).tsum_sub hn] at h
    apply h.trans
    refine ((hp.mul_left _).sub hn).tsum_le_tsum (fun k => ?_) (hsum x).summable
    rcases le_total (d k) 0 with hd | hd
    · rw [max_eq_right hd, max_eq_left (neg_nonneg.mpr hd)]
      nlinarith [mul_le_mul_of_nonpos_left (hhi k) hd]
    · rw [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd)]
      nlinarith [mul_le_mul_of_nonneg_left (hlo k) hd]
  have hz : (0 : ℕ → ℝ) ∈ mixtures c := by
    exact ⟨_, ((Stieltjes.atom hc).scale (le_refl 0)), by ext; simp⟩
  have hu0 := hl _ hz
  rw [map_zero] at hu0
  exact (hxu.trans hu0).not_ge hL

end TruthMines.KorenblumKernelInequalities
