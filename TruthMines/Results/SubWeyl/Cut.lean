module

public import TruthMines.Results.SubWeyl.Gentle

/-!
# Truncating an inactive factor

A diagonal choice of the radius gives simultaneously subpower support
and decay faster than every power in the discarded part. This is needed
because the inactive factors can have unbounded derivatives, even when
their limiting logarithmic frequency is zero.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set
open scoped ContDiff

theorem Scale.nat_power (L : Scale) (a : ℝ) (k : ℕ) (i : ℕ) :
    (L.X a i)^k = L.X (k*a) i := by rw [Scale.X,Scale.X,← Real.exp_nat_mul,mul_assoc]

theorem Scale.X_mono {L : Scale} {i : ℕ} (hi : 0 < L.H i) {a b : ℝ} (h : a ≤ b) :
    L.X a i ≤ L.X b i := exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hi.le)

theorem Scale.X_unit {L : Scale} {i : ℕ} (hi : 0 < L.H i) {a : ℝ} (h : 0 ≤ a) :
    1 ≤ L.X a i := by simpa using X_mono hi h

variable {L : Scale} {f : Window}

theorem Scale.diagonal (L : Scale) {P : ℕ → ℕ → Prop} (h : ∀ m, ∀ᶠ i in L.F, P i m) :
    ∃ d : ℕ → ℕ, Tendsto d L.F atTop ∧ ∀ᶠ i in L.F, P i (d i) := by
  classical
  let t := fun n => ⌊L.H n⌋₊
  have ht : Tendsto t L.F atTop := tendsto_nat_floor_atTop.comp L.large
  refine ⟨fun n => Nat.findGreatest (P n) (t n),tendsto_atTop.mpr ?_,?_⟩
  · intro b
    filter_upwards [h b,ht.eventually_ge_atTop b] with i hi ti
    exact Nat.le_findGreatest ti hi
  · filter_upwards [h 0] with n hn using Nat.findGreatest_spec (Nat.zero_le _) hn

private theorem power_cut (hf : Light L f) (m : ℕ) :
    ∀ᶠ i in L.F, ∀ x, L.X (1/((m:ℝ)+1)) i ≤ |x| →
      ‖hat f i x‖ * decay x ≤ L.X (-(m:ℝ)) i := by
  let k := (m+1)^2
  obtain ⟨C,hc⟩ := hf.tail (4+k)
  filter_upwards [hc,(C.rate.const_mul 16 (by norm_num)) 1 zero_lt_one,L.pos] with i hi ci li x hx
  have hx' : 1 ≤ |x| := (Scale.X_unit li (by positivity)).trans hx
  have he : L.X (m+1) i ≤ |x|^k := by
    have hp := pow_le_pow_left₀ (L.positive _ i).le hx k
    rw [Scale.nat_power,show (k:ℝ)*(1/((m:ℝ)+1)) = m+1 by
      unfold k; push_cast; field_simp] at hp
    exact hp
  have hd : decay x ≤ 16*|x|^4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|x|) (by linarith : 1+|x| ≤ 2*|x|) 4
    norm_num [mul_pow] at h
    exact h
  apply le_of_mul_le_mul_right _ (L.positive ((m:ℝ)+1) i)
  rw [← Scale.plus,neg_add_cancel_left]
  calc
    _ ≤ (‖hat f i x‖ * (16*|x|^4)) * |x|^k := by gcongr; exact (L.positive _ i).le
    _ = 16*(|x|^(4+k) * ‖hat f i x‖) := by rw [pow_add]; ring
    _ ≤ 16*C i := mul_le_mul_of_nonneg_left (hi _) (by norm_num)
    _ ≤ _ := ci

theorem Light.cut_radius (hf : Light L f) :
    ∃ r : Budget L, ∀ a, ∀ᶠ i in L.F, ∀ x, r i ≤ |x| →
      ‖hat f i x‖ * decay x ≤ L.X a i := by
  obtain ⟨d,hd,hp⟩ := L.diagonal (power_cut hf)
  have hd' : Tendsto (fun i => (d i:ℝ)) L.F atTop := tendsto_natCast_atTop_atTop.comp hd
  let r := fun i => L.X (1/((d i:ℝ)+1)) i
  have h₁ : L.Upper r 0 := by
    intro a ha
    filter_upwards [L.pos,hd'.eventually_ge_atTop (1/a)] with i hi di
    apply Scale.X_mono hi
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(div_le_iff₀ ha).mp di]
  have h₂ : ∀ᶠ i in L.F, 1 ≤ r i := L.pos.mono fun i hi => Scale.X_unit hi (by positivity)
  refine ⟨⟨r,h₁,h₂⟩,?_⟩
  intro a
  filter_upwards [L.pos,hp,hd'.eventually_ge_atTop (-a)] with i hi pi di x hx
  exact (pi _ hx).trans (Scale.X_mono hi (by linarith))

def bump : ContDiffBump (0:ℝ) := ⟨1,2,zero_lt_one,by norm_num⟩

def mask (r : Budget L) : Window := fun i x => ↑(bump ((r i)⁻¹*x))

theorem real_jet {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    iteratedDeriv k (fun x => (g x : ℂ)) = fun x => (↑(iteratedDeriv k g x) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    exact funext fun x =>
      (((jet_smooth hg k).differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv

theorem mask_light (r : Budget L) : Light L (mask r) := by
  have h : ContDiff ℝ ∞ bump := bump.contDiff
  have hs : ∀ i, ContDiff ℝ ∞ (fun x => bump ((r i)⁻¹*x)) :=
    fun i => h.comp (contDiff_const.mul contDiff_id)
  refine ⟨⟨Eventually.of_forall fun i => Complex.ofRealCLM.contDiff.comp (hs i),?_⟩,
    r.add r,?_⟩
  · intro k
    have hc : HasCompactSupport (iteratedDeriv k bump) := by
      induction k with
      | zero => simpa using bump.hasCompactSupport
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    obtain ⟨C,hc'⟩ := hc.exists_bound_of_continuous (jet_smooth h k).continuous
    apply SoftOn.of_const (C := C)
    filter_upwards [r.unit] with i hi x _
    unfold jet mask
    rw [real_jet (hs i),Complex.norm_real,iteratedDeriv_comp_const_mul
      (h.of_le (by simp : (k:ℕ∞ω) ≤ ∞)),norm_mul]
    have he : ‖(r i)⁻¹^k‖ ≤ 1 := by
      rw [norm_pow,Real.norm_eq_abs,abs_of_pos (by linarith [inv_pos.mpr (zero_lt_one.trans_le hi)])]
      exact pow_le_one₀ (by have := zero_le_one.trans hi; positivity) (inv_le_one_of_one_le₀ hi)
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hc' _)
  · filter_upwards [r.unit] with i hi
    have hp := zero_lt_one.trans_le hi
    have ht : Function.support (mask r i) ⊆ Icc (-(r i+r i)) (r i+r i) := by
      intro x hx
      apply abs_le.mp
      by_contra! he
      exact hx (by
        rw [mask,bump.zero_of_le_dist,Complex.ofReal_zero]
        rw [Real.dist_eq,sub_zero,abs_mul,abs_inv,abs_of_pos hp,← div_eq_inv_mul,le_div_iff₀ hp]
        change 2 * r i ≤ |x|
        linarith)
    exact fun x hx => abs_le.mpr (closure_minimal ht isClosed_Icc hx)

theorem mask_error (r : Budget L) (hh : ∀ a, ∀ᶠ i in L.F, ∀ x, r i ≤ |x| →
    ‖hat f i x‖ * decay x ≤ L.X a i) :
    Accurate L (hat f) (fun i x => mask r i x * hat f i x) := by
  intro a
  filter_upwards [r.unit,hh a] with i hi he x
  have hp := zero_lt_one.trans_le hi
  rw [Pi.sub_apply,← one_sub_mul,norm_mul,mul_assoc]
  by_cases hx : |x| ≤ r i
  · have h : mask r i x = 1 := by
      rw [mask,bump.one_of_mem_closedBall,Complex.ofReal_one]
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_inv,abs_of_pos hp,
        ← div_eq_inv_mul]
      exact (div_le_one hp).mpr hx
    simpa [h] using (L.positive a i).le
  · apply le_trans _ (he _ (not_le.mp hx).le)
    apply mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (decay_pos x).le)
    rw [mask,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr bump.le_one)]
    exact sub_le_self _ bump.nonneg

end TruthMines.Results.SubWeyl
