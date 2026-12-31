module

public import TruthMines.Core.Analysis.WeightedVariance
public import TruthMines.Results.TuranPowerSum.EscapeAndGrowth

/-!
# Moments, Piecewise AM–GM Envelopes, and Chebyshev–Telescoping Gronwall Bound

At the first-escape index `k` (`EscapeData`), this module establishes:
1. Exact first- and second-moment summation-by-parts identities (`W + M = k A` and
   `M_2 + 2 W_1 + W = k^2 A`), Pythagorean radial variance reduction, and multi-band
   piecewise AM–GM upper envelopes on the first and second radial defect moments
   `L_1` and `L_2`.
2. Pre-escape vector coherence `c V_m ≤ ‖U_m‖` (`1 ≤ m ≤ k`, `c = 193/200`) and the
   exact finite-`k` Chebyshev–telescoping discrete Gronwall lower bound on
   `h = ‖U_k‖ / V_k`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

open scoped BigOperators

/-! ### Finite-Set Cauchy–Schwarz, Chebyshev, and Band-Tail Helpers -/

/-- Reciprocal-weight Cauchy–Schwarz derived from `TruthMines.Core.Analysis.weighted_sum_sq_le`. -/
theorem weighted_cs_div_sq {ι : Type*} (S : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) :
    (∑ i ∈ S, f i) ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, f i ^ 2 / w i := by
  have h0 := TruthMines.Core.Analysis.weighted_sum_sq_le S w (fun i => f i / w i)
    (fun i hi => (hw i hi).le)
  have h1 : ∑ i ∈ S, w i * (f i / w i) = ∑ i ∈ S, f i :=
    Finset.sum_congr rfl fun i hi => mul_div_cancel₀ _ (hw i hi).ne'
  have h2 : ∑ i ∈ S, w i * (f i / w i) ^ 2 = ∑ i ∈ S, f i ^ 2 / w i :=
    Finset.sum_congr rfl fun i hi => by
      have hne := (hw i hi).ne'
      field_simp [hne]
  rwa [h1, h2] at h0

/-- Chebyshev's sum inequality on `Finset.Ico 1 k` for a monotone sequence `a`
and an antitone sequence `b`. -/
theorem chebyshev_sum_Ico {k : ℕ} (a b : ℕ → ℝ)
    (ha : ∀ i j, 1 ≤ i → i ≤ j → j < k → a i ≤ a j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → j < k → b j ≤ b i) :
    (((k - 1 : ℕ) : ℝ)) * (∑ i ∈ Finset.Ico 1 k, a i * b i) ≤
      (∑ i ∈ Finset.Ico 1 k, a i) * (∑ j ∈ Finset.Ico 1 k, b j) := by
  set S := Finset.Ico 1 k
  have hpair : ∀ i ∈ S, ∀ j ∈ S, (a i - a j) * (b i - b j) ≤ 0 := by
    intro i hi j hj
    obtain ⟨hi1, hik⟩ := Finset.mem_Ico.1 hi
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
    rcases le_total i j with hij | hji
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (ha i j hi1 hij hjk))
        (sub_nonneg.2 (hb i j hi1 hij hjk))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (ha j i hj1 hji hik))
        (sub_nonpos.2 (hb j i hj1 hji hik))
  have hsum_nonpos : ∑ i ∈ S, ∑ j ∈ S, (a i - a j) * (b i - b j) ≤ 0 :=
    Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => hpair i hi j hj
  have hcard : (S.card : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    dsimp [S]; rw [Nat.card_Ico]
  have hexp : ∑ i ∈ S, ∑ j ∈ S, (a i - a j) * (b i - b j) =
      2 * (S.card : ℝ) * (∑ i ∈ S, a i * b i) -
        2 * (∑ i ∈ S, a i) * (∑ j ∈ S, b j) := by
    have hinner : ∀ i ∈ S, ∑ j ∈ S, (a i - a j) * (b i - b j) =
        (S.card : ℝ) * (a i * b i) - a i * (∑ j ∈ S, b j) -
          b i * (∑ j ∈ S, a j) + ∑ j ∈ S, a j * b j := by
      intro i _
      have hrew : ∀ j ∈ S, (a i - a j) * (b i - b j) =
          ((a i * b i - a i * b j) - b i * a j) + a j * b j := fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp, hcard] at hsum_nonpos
  linarith

/-- Exact finite-`k` tail-band sum bound: for `0 < tb` and `ta ≤ tb`, the number of integers
`j ∈ [1, k - 1]` with `(ta / tb) * k < j` is at most `(1 - ta / tb) * k`. -/
theorem sum_filter_gt_band_le {k ta tb : ℕ} (htb : 0 < tb) (htab : ta ≤ tb)
    (F : ℕ → ℝ) {B : ℝ} (hF_nn : ∀ j ∈ Finset.Ico 1 k, 0 ≤ F j)
    (hF_le : ∀ j ∈ Finset.Ico 1 k, F j ≤ B) (hB : 0 ≤ B) :
    ∑ j ∈ (Finset.Ico 1 k).filter (fun j : ℕ => ((ta : ℝ) / (tb : ℝ)) * (k : ℝ) < (j : ℝ)), F j ≤
      min (∑ j ∈ Finset.Ico 1 k, F j) ((1 - (ta : ℝ) / (tb : ℝ)) * (k : ℝ) * B) := by
  set S := (Finset.Ico 1 k).filter (fun j : ℕ => ((ta : ℝ) / (tb : ℝ)) * (k : ℝ) < (j : ℝ))
  refine le_min ?_ ?_
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j hj _ => hF_nn j hj)
  · have htbR : (0 : ℝ) < (tb : ℝ) := by exact_mod_cast htb
    let m0 : ℕ := (ta * k) / tb
    have hsub : S ⊆ Finset.Ico (m0 + 1) k := by
      intro j hj
      obtain ⟨hj_mem, hj_gt⟩ := Finset.mem_filter.1 hj
      obtain ⟨_, hjk⟩ := Finset.mem_Ico.1 hj_mem
      rw [Finset.mem_Ico]
      refine ⟨?_, hjk⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ htbR] at hj_gt
      have hnat_lt : ta * k < j * tb := by exact_mod_cast hj_gt
      have hdiv_mod : tb * m0 + (ta * k) % tb = ta * k := Nat.div_add_mod (ta * k) tb
      by_contra! hj_lt
      have hj_le : j ≤ m0 := Nat.lt_succ_iff.1 hj_lt
      have h1 : j * tb ≤ tb * m0 := by rw [mul_comm]; exact Nat.mul_le_mul_left tb hj_le
      omega
    have hcard_nat : S.card ≤ k - (m0 + 1) :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
    have hcard_real : (S.card : ℝ) ≤ (1 - (ta : ℝ) / (tb : ℝ)) * (k : ℝ) := by
      have h1 : (S.card : ℝ) ≤ ((k - (m0 + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      refine h1.trans ?_
      by_cases hkm : k ≤ m0 + 1
      · rw [Nat.sub_eq_zero_of_le hkm, Nat.cast_zero]
        have hle1 : (ta : ℝ) / (tb : ℝ) ≤ 1 := by rw [div_le_one htbR]; exact_mod_cast htab
        exact mul_nonneg (sub_nonneg.2 hle1) (Nat.cast_nonneg k)
      · push Not at hkm
        have hdiv_mod : tb * m0 + (ta * k) % tb = ta * k := Nat.div_add_mod (ta * k) tb
        have hmod_lt : (ta * k) % tb < tb := Nat.mod_lt (ta * k) htb
        have hnat_ineq : tb * (k - (m0 + 1)) ≤ (tb - ta) * k := by
          have hlt_m0 : ta * k < tb * (m0 + 1) := by
            rw [mul_add, mul_one]; omega
          have hsub_mul : (tb - ta) * k + ta * k = tb * k := by
            rw [← Nat.add_mul, Nat.sub_add_cancel htab]
          have hmul_sub : tb * (k - (m0 + 1)) + tb * (m0 + 1) = tb * k := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        have hR_ineq : (tb : ℝ) * ((k - (m0 + 1) : ℕ) : ℝ) ≤ ((tb - ta : ℕ) : ℝ) * (k : ℝ) := by
          exact_mod_cast hnat_ineq
        rw [Nat.cast_sub htab] at hR_ineq
        have hrew : (1 - (ta : ℝ) / (tb : ℝ)) * (k : ℝ) = (((tb : ℝ) - (ta : ℝ)) * (k : ℝ)) / (tb : ℝ) := by
          field_simp [htbR.ne']
        rw [hrew, le_div_iff₀ htbR]
        linarith
    calc ∑ j ∈ S, F j
        ≤ ∑ _j ∈ S, B := Finset.sum_le_sum fun j hj => hF_le j (Finset.filter_subset _ _ hj)
      _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((1 - (ta : ℝ) / (tb : ℝ)) * (k : ℝ)) * B := mul_le_mul_of_nonneg_right hcard_real hB
      _ = (1 - (ta : ℝ) / (tb : ℝ)) * (k : ℝ) * B := by ring

/-! ### First Moment, Pythagorean Variance, and 4-Band AM–GM Envelope -/

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

theorem s_le_one : E.s ≤ 1 := by
  unfold s X A
  exact (div_le_one E.A_pos).2 (XSeq_le_ASeq hn z (E.k - 1))

theorem X_le_sA {j : ℕ} (hjk : j < E.k) : XSeq hn z j ≤ E.s * E.A := by
  rw [← E.X_eq_sA]
  have hmono : ∀ a b, a ≤ b → b < E.k → XSeq hn z a ≤ XSeq hn z b := by
    intro a b hab hbk; induction b with
    | zero => rw [show a = 0 by omega]
    | succ p ih =>
      by_cases hle : a ≤ p
      · exact (ih hle (by omega)).trans (by simpa using E.hXmono (p + 1) (by omega) hbk)
      · rw [show a = p + 1 by omega]
  exact hmono j (E.k - 1) (by omega) (by have := E.hk2; omega)

theorem Vm_eq_sum_range : E.Vm = ∑ i ∈ Finset.range (E.k - 1), XSeq hn z i := by
  unfold Vm
  refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
  · intro j1 hj1 j2 hj2 _; simp only [Finset.mem_Ico] at hj1 hj2; omega
  · intro i hi; simp only [Finset.mem_range] at hi
    exact ⟨i + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

theorem Vm_eq : E.Vm = E.V - E.X := by
  rw [E.Vm_eq_sum_range]; unfold V VSeq X
  have hk : E.k = (E.k - 1) + 1 := by have := E.hk2; omega
  conv_rhs => rw [hk, Finset.sum_range_succ, ← hk]
  ring

theorem Vm_pos : 0 < E.Vm := by
  rw [E.Vm_eq_sum_range]
  have h0 : 0 ∈ Finset.range (E.k - 1) := Finset.mem_range.2 (by have := E.hk2; omega)
  have hge := Finset.single_le_sum (fun i _ => XSeq_nonneg hn z i) h0
  rw [XSeq_zero] at hge
  linarith

theorem V_pos : 0 < E.V := by have := E.Vm_eq; linarith [E.Vm_pos, E.X_pos]
theorem v_pos : 0 < E.v := div_pos E.V_pos E.kA_pos
theorem vm_pos : 0 < E.vm := div_pos E.Vm_pos E.kA_pos

theorem vm_eq : E.vm = E.v - E.s / (E.k : ℝ) := by
  unfold vm v
  rw [E.Vm_eq, E.X_eq_sA, sub_div]
  congr 1
  field_simp [E.A_pos.ne', E.kR_pos.ne']

theorem v_le_s : E.v ≤ E.s := by
  unfold v; rw [div_le_iff₀ E.kA_pos]
  calc E.V = ∑ j ∈ Finset.range E.k, XSeq hn z j := rfl
    _ ≤ ∑ _j ∈ Finset.range E.k, E.s * E.A :=
        Finset.sum_le_sum fun j hj => E.X_le_sA (Finset.mem_range.1 hj)
    _ = E.s * ((E.k : ℝ) * E.A) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem vm_le_v : E.vm ≤ E.v := by
  rw [E.vm_eq]
  have : 0 ≤ E.s / (E.k : ℝ) := div_nonneg E.s_pos.le E.kR_pos.le
  linarith

theorem W_add_M : E.W + E.M = (E.k : ℝ) * E.A := by
  have hgen : ∀ m, 1 ≤ m →
      (∑ j ∈ Finset.range m, ASeq hn z j) + (∑ j ∈ Finset.range m, (j : ℝ) * aSeq hn z j) =
        (m : ℝ) * ASeq hn z (m - 1) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [ASeq_zero]
      | succ q =>
        have h1 := ih (by omega); simp only [Nat.add_sub_cancel] at h1 ⊢
        rw [Finset.sum_range_succ (f := fun j => ASeq hn z j),
            Finset.sum_range_succ (f := fun j => (j : ℝ) * aSeq hn z j)]
        have hAs := ASeq_succ hn z q
        push_cast at h1 ⊢
        linear_combination h1 - ((q : ℝ) + 1) * hAs
  exact hgen E.k (by have := E.hk2; omega)

/-- Normalized first moment `m_1 = M / (k A)`. -/
noncomputable def m1 : ℝ := E.M / ((E.k : ℝ) * E.A)

/-- Mean-shift slopes `γ = m_1 / v = M / V` and `γ_M = m_1 / v_m = M / V_m`. -/
noncomputable def gam : ℝ := E.m1 / E.v
noncomputable def gamM : ℝ := E.m1 / E.vm

/-- Normalized `L^1` first radial defect `L_1 = (1 / (k A)) ∑_{1 ≤ j < k} |j a_j - r X_{j-1}|`. -/
noncomputable def L1 : ℝ :=
  (1 / ((E.k : ℝ) * E.A)) *
    ∑ j ∈ Finset.Ico 1 E.k, |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|

/-- First-moment residual `τ = 1 + dV / r - (r + 1 / r) v = m_1 - r v`. -/
noncomputable def tau : ℝ := 1 + E.dV / rVal - (rVal + 1 / rVal) * E.v

theorem M_eq_Ico : E.M = ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * aSeq hn z j := by
  unfold M
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]
    have := E.hk2; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; simp

theorem m1_pos : 0 < E.m1 := by
  have ha1 : 0 < aSeq hn z 1 := by
    have h1 := norm_N1_le hn z E.hz0 E.hS (l := 1) le_rfl (by have := E.hk2; have := E.hk_le; omega)
    simp only [Nat.sub_self, CSeq_zero, ASeq_zero, mul_one, Nat.cast_one, one_mul] at h1
    have htri := norm_sub_norm_le (1 : ℂ) (bSeq hn z 1)
    rw [norm_one] at htri
    have hq1 : qVal < 1 := qVal_lt_rVal.trans rVal_lt_one
    unfold aSeq; linarith
  have hM : 0 < E.M := by
    unfold M
    have hge := Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * aSeq hn z j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg j) (aSeq_nonneg hn z j))
      (Finset.mem_range.2 (by have := E.hk2; omega : 1 < E.k))
    simp only [Nat.cast_one, one_mul] at hge; linarith
  exact div_pos hM E.kA_pos

theorem m1_le_one : E.m1 ≤ 1 := by
  unfold m1
  rw [div_le_one E.kA_pos]
  have hW_nn : 0 ≤ E.W := Finset.sum_nonneg fun j _ => (ASeq_pos hn z j).le
  linarith [E.W_add_M]

theorem m1_eq : E.m1 = (rVal + E.dV - E.v) / rVal := by
  have hWM := E.W_add_M
  have hdV : E.V - rVal * E.W = (E.k : ℝ) * E.A * E.dV := by
    unfold dV; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  have hV : E.V = (E.k : ℝ) * E.A * E.v := by
    unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  have hM : E.M = (E.k : ℝ) * E.A * E.m1 := by
    unfold m1; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  have hr : rVal ≠ 0 := rVal_pos.ne'
  rw [eq_div_iff hr]
  apply mul_left_cancel₀ E.kA_pos.ne'
  linear_combination rVal * hWM + hdV - hV - rVal * hM

theorem tau_eq_m1_sub_rv : E.tau = E.m1 - rVal * E.v := by
  rw [E.m1_eq]; unfold tau
  have hr := rVal_pos.ne'
  field_simp [hr]; ring

theorem gam_pos : 0 < E.gam := div_pos E.m1_pos E.v_pos
theorem gamM_pos : 0 < E.gamM := div_pos E.m1_pos E.vm_pos
theorem gam_mul_v : E.gam * E.v = E.m1 := div_mul_cancel₀ _ E.v_pos.ne'
theorem gamM_mul_vm : E.gamM * E.vm = E.m1 := div_mul_cancel₀ _ E.vm_pos.ne'

theorem abs_tau_le : |E.tau| ≤ rVal * E.s / (E.k : ℝ) + E.L1 := by
  rw [E.tau_eq_m1_sub_rv]
  have hdiff : E.m1 - rVal * E.v =
      (1 / ((E.k : ℝ) * E.A)) *
        (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))) -
        rVal * E.s / (E.k : ℝ) := by
    have hsum_eq : ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) =
        E.M - rVal * E.Vm := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← E.M_eq_Ico]; rfl
    rw [hsum_eq]
    have h1 : (1 / ((E.k : ℝ) * E.A)) * (E.M - rVal * E.Vm) = E.m1 - rVal * E.vm := by
      unfold m1 vm; ring
    rw [h1, E.vm_eq]; ring
  rw [hdiff]
  have habs_sum : |∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))| ≤
      ∑ j ∈ Finset.Ico 1 E.k, |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hmul := mul_le_mul_of_nonneg_left habs_sum (one_div_nonneg.2 E.kA_pos.le)
  have hrs_nn : 0 ≤ rVal * E.s / (E.k : ℝ) := by positivity [rVal_pos, E.s_pos, E.kR_pos]
  calc |(1 / ((E.k : ℝ) * E.A)) *
          (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))) -
          rVal * E.s / (E.k : ℝ)|
      ≤ |(1 / ((E.k : ℝ) * E.A)) *
          (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)))| +
          |rVal * E.s / (E.k : ℝ)| := abs_sub _ _
    _ = (1 / ((E.k : ℝ) * E.A)) *
          |∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))| +
          rVal * E.s / (E.k : ℝ) := by
        rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 E.kA_pos.le), abs_of_nonneg hrs_nn]
    _ ≤ E.L1 + rVal * E.s / (E.k : ℝ) := add_le_add hmul le_rfl
    _ = rVal * E.s / (E.k : ℝ) + E.L1 := add_comm _ _

theorem abs_tau_le_invk : |E.tau| ≤ rVal / (E.k : ℝ) + E.L1 := by
  refine E.abs_tau_le.trans (add_le_add ?_ le_rfl)
  rw [div_le_div_iff_of_pos_right E.kR_pos]
  nlinarith [rVal_pos, E.s_le_one]

/-- Normalized `R_1` radial variance sum. -/
noncomputable def R1Sum : ℝ :=
  (1 / ((E.k : ℝ) * E.A)) *
    ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)

theorem sum_delta_shift_eq :
    ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) =
      (E.k : ℝ) * E.A * (E.dV - E.t / (E.k : ℝ)) := by
  have hbij : ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) =
      ∑ i ∈ Finset.range (E.k - 1), deltaSeq hn z i := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 _; simp only [Finset.mem_Ico] at hj1 hj2; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hfull : ∑ i ∈ Finset.range (E.k - 1), deltaSeq hn z i =
      (∑ i ∈ Finset.range E.k, deltaSeq hn z i) - deltaSeq hn z (E.k - 1) := by
    have hk : E.k = (E.k - 1) + 1 := by have := E.hk2; omega
    conv_rhs => rw [hk, Finset.sum_range_succ, ← hk]
    ring
  have hsum_del : ∑ i ∈ Finset.range E.k, deltaSeq hn z i = (E.k : ℝ) * E.A * E.dV := by
    rw [← E.V_sub_rW_eq]; unfold dV; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  rw [hbij, hfull, hsum_del, ← E.tA_eq]
  have hk_ne := E.kR_pos.ne'
  field_simp [hk_ne]

theorem sum_delta_shift_ge :
    (E.k : ℝ) * E.A * max 0 (E.dV - E.t / (E.k : ℝ)) ≤
      ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) := by
  have hnn : 0 ≤ ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) :=
    Finset.sum_nonneg fun j hj => by
      linarith [(E.hdel (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).1, rVal_lt_one]
  by_cases h0 : E.dV - E.t / (E.k : ℝ) ≤ 0
  · rw [max_eq_left h0, mul_zero]; exact hnn
  · rw [max_eq_right (le_of_not_ge h0), E.sum_delta_shift_eq]

theorem R1Sum_le :
    E.R1Sum ≤ 2 * xiVal * E.v + 2 * (1 - E.rho) * E.e - kapVal * max 0 (E.dV - E.t / (E.k : ℝ)) := by
  unfold R1Sum
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico 1 E.k) =>
    E.hR1 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hs1 : ∑ j ∈ Finset.Ico 1 E.k, 2 * xiVal * XSeq hn z (j - 1) = 2 * xiVal * E.Vm := by
    rw [← Finset.mul_sum]; rfl
  have hs2 : ∑ j ∈ Finset.Ico 1 E.k, kapVal * deltaSeq hn z (j - 1) =
      kapVal * ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) := by rw [← Finset.mul_sum]
  have hs3 : ∑ j ∈ Finset.Ico 1 E.k, 2 * (j : ℝ) * etaSeq hn z j =
      2 * ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1, hs2, hs3] at hsum
  have hVm_le : E.Vm ≤ (E.k : ℝ) * E.A * E.v := by
    have : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    rw [this]; exact mul_le_mul_of_nonneg_left E.vm_le_v E.kA_pos.le
  have he2 := E.eta_weighted_sums_w.2.1
  have hdel := mul_le_mul_of_nonneg_left E.sum_delta_shift_ge kapVal_pos.le
  have hcomb : ∑ j ∈ Finset.Ico 1 E.k,
      ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      (E.k : ℝ) * E.A *
        (2 * xiVal * E.v + 2 * (1 - E.rho) * E.e - kapVal * max 0 (E.dV - E.t / (E.k : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_left hVm_le (by positivity [xiVal_pos] : 0 ≤ 2 * xiVal)
    have h2 := mul_le_mul_of_nonneg_left he2 (by norm_num : (0 : ℝ) ≤ 2)
    have hrw : 2 * xiVal * ((E.k : ℝ) * E.A * E.v) -
        kapVal * ((E.k : ℝ) * E.A * max 0 (E.dV - E.t / (E.k : ℝ))) +
        2 * ((E.k : ℝ) * E.A * ((1 - E.rho) * E.e)) =
        (E.k : ℝ) * E.A *
          (2 * xiVal * E.v + 2 * (1 - E.rho) * E.e - kapVal * max 0 (E.dV - E.t / (E.k : ℝ))) := by ring
    exact hsum.trans ((add_le_add (sub_le_sub h1 hdel) h2).trans_eq hrw)
  calc (1 / ((E.k : ℝ) * E.A)) *
        ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)
      ≤ (1 / ((E.k : ℝ) * E.A)) * ((E.k : ℝ) * E.A *
          (2 * xiVal * E.v + 2 * (1 - E.rho) * E.e - kapVal * max 0 (E.dV - E.t / (E.k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcomb (one_div_nonneg.2 E.kA_pos.le)
    _ = _ := by rw [← mul_assoc, one_div_mul_cancel E.kA_pos.ne', one_mul]

/-- Exact Pythagorean reduction of the `γ_M`-centered radial variance. -/
theorem pythagorean_centered_R1 :
    (1 / ((E.k : ℝ) * E.A)) *
      ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) =
      E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm := by
  have hsum_zero : ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← E.M_eq_Ico]
    change E.M - E.gamM * E.Vm = 0
    have hVm : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    have hM : E.M = (E.k : ℝ) * E.A * E.m1 := by unfold m1; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    rw [hVm, hM]
    calc (E.k : ℝ) * E.A * E.m1 - E.gamM * ((E.k : ℝ) * E.A * E.vm)
        = (E.k : ℝ) * E.A * (E.m1 - E.gamM * E.vm) := by ring
      _ = 0 := by rw [E.gamM_mul_vm, sub_self, mul_zero]
  have hterm : ∀ j ∈ Finset.Ico 1 E.k,
      ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) =
        ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) +
          2 * (E.gamM - rVal) * ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) +
          (E.gamM - rVal) ^ 2 * XSeq hn z (j - 1) := by
    intro j hj
    have hXp : XSeq hn z (j - 1) ≠ 0 :=
      (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).ne'
    field_simp [hXp]; ring
  unfold R1Sum
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero]
  change _ = (1 / ((E.k : ℝ) * E.A)) * (_ + (E.gamM - rVal) ^ 2 * E.Vm) - _
  unfold vm
  ring

theorem L1_le_cs : E.L1 ≤ Real.sqrt (E.v * E.R1Sum) := by
  have hR1_nn : 0 ≤ E.R1Sum :=
    mul_nonneg (one_div_nonneg.2 E.kA_pos.le)
      (Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _)
        (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).le)
  have hL1_nn : 0 ≤ E.L1 :=
    mul_nonneg (one_div_nonneg.2 E.kA_pos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hcs := weighted_cs_div_sq (Finset.Ico 1 E.k)
    (fun j => XSeq hn z (j - 1))
    (fun j => |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|)
    (fun j hj => E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega))
  simp_rw [sq_abs] at hcs
  have hsq : E.L1 ^ 2 ≤ (Real.sqrt (E.v * E.R1Sum)) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg E.v_pos.le hR1_nn)]
    unfold L1 R1Sum
    have hVm_le : (∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1)) ≤ (E.k : ℝ) * E.A * E.v := by
      change E.Vm ≤ _
      have : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
      rw [this]; exact mul_le_mul_of_nonneg_left E.vm_le_v E.kA_pos.le
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 E.k,
        ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) :=
      Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _)
        (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).le
    calc ((1 / ((E.k : ℝ) * E.A)) *
            ∑ j ∈ Finset.Ico 1 E.k, |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|) ^ 2
        = (1 / ((E.k : ℝ) * E.A)) ^ 2 *
            (∑ j ∈ Finset.Ico 1 E.k, |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|) ^ 2 := by ring
      _ ≤ (1 / ((E.k : ℝ) * E.A)) ^ 2 *
            (((E.k : ℝ) * E.A * E.v) *
              ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hVm_le hsum_nn)) (sq_nonneg _)
      _ = E.v * ((1 / ((E.k : ℝ) * E.A)) *
            ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) := by
          have hk_ne := E.kR_pos.ne'; have hA_ne := E.A_pos.ne'
          set S := ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)
          field_simp [hk_ne, hA_ne]
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg _) hsq

theorem abs_radial_le_amgm {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < E.k) {M : ℝ} (hM : 0 < M) :
    |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| ≤
      (xiVal / M + M / 2) * XSeq hn z (j - 1) + ((j : ℝ) / M) * etaSeq hn z j -
        (kapVal / (2 * M)) * deltaSeq hn z (j - 1) := by
  set d := |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|
  set x := XSeq hn z (j - 1)
  have hx : 0 < x := E.hXpos (j - 1) (by omega)
  have hamgm : d ≤ (M / 2) * x + (1 / (2 * M)) * (d ^ 2 / x) := by
    have h2Mx : 0 < 2 * M * x := by positivity
    have hdiff : (M / 2) * x + (1 / (2 * M)) * (d ^ 2 / x) - d =
        (d - M * x) ^ 2 / (2 * M * x) := by
      field_simp [hM.ne', hx.ne']; ring
    have hnn : 0 ≤ (d - M * x) ^ 2 / (2 * M * x) := div_nonneg (sq_nonneg _) h2Mx.le
    linarith
  have hr1 := E.hR1 j hj1 hjk
  rw [ ← sq_abs] at hr1
  change d ^ 2 / x ≤ 2 * xiVal * x - kapVal * deltaSeq hn z (j - 1) + 2 * (j : ℝ) * etaSeq hn z j at hr1
  have hmul := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 1 / (2 * M))
  have hrew : (M / 2) * x + (1 / (2 * M)) *
      (2 * xiVal * x - kapVal * deltaSeq hn z (j - 1) + 2 * (j : ℝ) * etaSeq hn z j) =
      (xiVal / M + M / 2) * x + ((j : ℝ) / M) * etaSeq hn z j -
        (kapVal / (2 * M)) * deltaSeq hn z (j - 1) := by
    field_simp [hM.ne']; ring
  linarith

/-- Parameterized 4-band `(3/5, 17/20, 19/20, 1)` piecewise AM–GM upper bound on `L_1`. -/
theorem L1_le_amgm4 {mug nug M0 M1 M2 M3 phi0 phi1 phi2 phi3 : ℝ}
    (hmug : 0 ≤ mug) (hnug : 0 < nug)
    (hM0 : 0 < M0) (hM01 : M0 ≤ M1) (hM12 : M1 ≤ M2) (hM23 : M2 ≤ M3)
    (hphi01 : phi0 ≤ phi1) (hphi12 : phi1 ≤ phi2) (hphi23 : phi2 ≤ phi3)
    (hp0 : xiVal / M0 + M0 / 2 ≤ phi0) (hp1 : xiVal / M1 + M1 / 2 ≤ phi1)
    (hp2 : xiVal / M2 + M2 / 2 ≤ phi2) (hp3 : xiVal / M3 + M3 / 2 ≤ phi3)
    (hb0 : 3 ≤ M0 * (2 * mug + 3 * nug))
    (hb1 : 17 ≤ M1 * (3 * mug + 17 * nug))
    (hb2 : 19 ≤ M2 * (mug + 19 * nug))
    (hb3 : 1 ≤ M3 * nug) :
    E.L1 ≤ mug * E.dVeff + nug * ((1 - E.rho) * E.e) + phi0 * E.v +
      (phi1 - phi0) * min E.v ((2 / 5 : ℝ) * E.s) +
      (phi2 - phi1) * min E.v ((3 / 20 : ℝ) * E.s) +
      (phi3 - phi2) * min E.v ((1 / 20 : ℝ) * E.s) -
      (kapVal / (2 * M3)) * max 0 (E.dV - E.t / (E.k : ℝ)) := by
  have hM1 : 0 < M1 := hM0.trans_le hM01
  have hM2 : 0 < M2 := hM1.trans_le hM12
  have hM3 : 0 < M3 := hM2.trans_le hM23
  let p1 : ℕ → Prop := fun j => ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) * (E.k : ℝ) < (j : ℝ)
  let p2 : ℕ → Prop := fun j => ((17 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) * (E.k : ℝ) < (j : ℝ)
  let p3 : ℕ → Prop := fun j => ((19 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) * (E.k : ℝ) < (j : ℝ)
  classical
  have hpt : ∀ j ∈ Finset.Ico 1 E.k,
      |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| ≤
        (phi0 * XSeq hn z (j - 1) +
          (phi1 - phi0) * (if p1 j then XSeq hn z (j - 1) else 0) +
          (phi2 - phi1) * (if p2 j then XSeq hn z (j - 1) else 0) +
          (phi3 - phi2) * (if p3 j then XSeq hn z (j - 1) else 0)) +
        (mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) * etaSeq hn z j -
        (kapVal / (2 * M3)) * deltaSeq hn z (j - 1) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hk_sub_nn : (0 : ℝ) ≤ (E.k : ℝ) - (j : ℝ) := sub_nonneg.2 (by exact_mod_cast hjk.le)
    have hx_nn : 0 ≤ XSeq hn z (j - 1) := XSeq_nonneg hn z (j - 1)
    have heta_nn : 0 ≤ etaSeq hn z j := E.heta_nn j hj1 hjk
    have hdel_nn : 0 ≤ deltaSeq hn z (j - 1) := by
      linarith [(E.hdel (j - 1) (by omega)).1, rVal_lt_one]
    have hkap_le : ∀ {M : ℝ}, 0 < M → M ≤ M3 →
        (kapVal / (2 * M3)) * deltaSeq hn z (j - 1) ≤ (kapVal / (2 * M)) * deltaSeq hn z (j - 1) := by
      intro M hM hMM3
      refine mul_le_mul_of_nonneg_right ?_ hdel_nn
      exact div_le_div_of_nonneg_left kapVal_pos.le (by positivity) (by linarith)
    by_cases h1 : p1 j
    · by_cases h2 : p2 j
      · by_cases h3 : p3 j
        · -- Band 3: (19/20) k < j < k
          have heta_c : (j : ℝ) / M3 ≤ mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ) := by
            rw [div_le_iff₀ hM3]
            have hjn : (j : ℝ) ≤ (j : ℝ) * (M3 * nug) := le_mul_of_one_le_right hjR hb3
            have hm0_nn : 0 ≤ (M3 * mug) * ((E.k : ℝ) - (j : ℝ)) :=
              mul_nonneg (mul_nonneg hM3.le hmug) hk_sub_nn
            linarith
          have ham := E.abs_radial_le_amgm hj1 hjk hM3
          simp only [h1, h2, h3, ↓reduceIte]
          have hphi_x := mul_le_mul_of_nonneg_right hp3 hx_nn
          have heta_x := mul_le_mul_of_nonneg_right heta_c heta_nn
          have hgoal_lin : (xiVal / M3 + M3 / 2) * XSeq hn z (j - 1) + ((j : ℝ) / M3) * etaSeq hn z j -
              (kapVal / (2 * M3)) * deltaSeq hn z (j - 1) ≤
              (phi0 * XSeq hn z (j - 1) + (phi1 - phi0) * XSeq hn z (j - 1) +
                (phi2 - phi1) * XSeq hn z (j - 1) + (phi3 - phi2) * XSeq hn z (j - 1)) +
              (mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) * etaSeq hn z j -
              (kapVal / (2 * M3)) * deltaSeq hn z (j - 1) := by
            have : phi0 * XSeq hn z (j - 1) + (phi1 - phi0) * XSeq hn z (j - 1) +
                (phi2 - phi1) * XSeq hn z (j - 1) + (phi3 - phi2) * XSeq hn z (j - 1) =
                phi3 * XSeq hn z (j - 1) := by ring
            rw [this]
            exact sub_le_sub_right (add_le_add hphi_x heta_x) _
          exact ham.trans hgoal_lin
        · -- Band 2: (17/20) k < j ≤ (19/20) k
          have hj_ub : (j : ℝ) ≤ (19 / 20 : ℝ) * (E.k : ℝ) := by
            dsimp [p3] at h3; norm_num at h3; linarith
          have heta_c : (j : ℝ) / M2 ≤ mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ) := by
            rw [div_le_iff₀ hM2]
            have h19 : (j : ℝ) ≤ 19 * ((E.k : ℝ) - (j : ℝ)) := by linarith
            have hm19 := mul_le_mul_of_nonneg_left h19 (mul_nonneg hM2.le hmug)
            have hb19 := mul_le_mul_of_nonneg_right hb2 hjR
            linarith
          have ham := E.abs_radial_le_amgm hj1 hjk hM2
          simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero]
          have hphi_x := mul_le_mul_of_nonneg_right hp2 hx_nn
          have heta_x := mul_le_mul_of_nonneg_right heta_c heta_nn
          have hk_x := hkap_le hM2 hM23
          have hrew_p : phi0 * XSeq hn z (j - 1) + (phi1 - phi0) * XSeq hn z (j - 1) +
              (phi2 - phi1) * XSeq hn z (j - 1) = phi2 * XSeq hn z (j - 1) := by ring
          rw [hrew_p]
          exact ham.trans (sub_le_sub (add_le_add hphi_x heta_x) hk_x)
      · -- Band 1: (3/5) k < j ≤ (17/20) k
        have hn3 : ¬ p3 j := fun h3 => h2 (lt_trans (by push_cast; linarith [E.kR_pos]) h3)
        have hj_ub : (j : ℝ) ≤ (17 / 20 : ℝ) * (E.k : ℝ) := by
          dsimp [p2] at h2; norm_num at h2; linarith
        have heta_c : (j : ℝ) / M1 ≤ mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ) := by
          rw [div_le_iff₀ hM1]
          have h17 : 3 * (j : ℝ) ≤ 17 * ((E.k : ℝ) - (j : ℝ)) := by linarith
          have hm17 := mul_le_mul_of_nonneg_left h17 (mul_nonneg hM1.le hmug)
          have hb17 := mul_le_mul_of_nonneg_right hb1 hjR
          linarith
        have ham := E.abs_radial_le_amgm hj1 hjk hM1
        simp only [h1, h2, hn3, ↓reduceIte, mul_zero, add_zero]
        have hphi_x := mul_le_mul_of_nonneg_right hp1 hx_nn
        have heta_x := mul_le_mul_of_nonneg_right heta_c heta_nn
        have hk_x := hkap_le hM1 (hM12.trans hM23)
        have hrew_p : phi0 * XSeq hn z (j - 1) + (phi1 - phi0) * XSeq hn z (j - 1) =
            phi1 * XSeq hn z (j - 1) := by ring
        rw [hrew_p]
        exact ham.trans (sub_le_sub (add_le_add hphi_x heta_x) hk_x)
    · -- Band 0: j ≤ (3/5) k
      have hn2 : ¬ p2 j := fun h2 => h1 (lt_trans (by push_cast; linarith [E.kR_pos]) h2)
      have hn3 : ¬ p3 j := fun h3 => hn2 (lt_trans (by push_cast; linarith [E.kR_pos]) h3)
      have hj_ub : (j : ℝ) ≤ (3 / 5 : ℝ) * (E.k : ℝ) := by
        dsimp [p1] at h1; norm_num at h1; linarith
      have heta_c : (j : ℝ) / M0 ≤ mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ) := by
        rw [div_le_iff₀ hM0]
        have h35 : 2 * (j : ℝ) ≤ 3 * ((E.k : ℝ) - (j : ℝ)) := by linarith
        have hm35 := mul_le_mul_of_nonneg_left h35 (mul_nonneg hM0.le hmug)
        have hb35 := mul_le_mul_of_nonneg_right hb0 hjR
        linarith
      have ham := E.abs_radial_le_amgm hj1 hjk hM0
      simp only [h1, hn2, hn3, ↓reduceIte, mul_zero, add_zero]
      have hphi_x := mul_le_mul_of_nonneg_right hp0 hx_nn
      have heta_x := mul_le_mul_of_nonneg_right heta_c heta_nn
      have hk_x := hkap_le hM0 (hM01.trans (hM12.trans hM23))
      exact ham.trans (sub_le_sub (add_le_add hphi_x heta_x) hk_x)
  have hsum := Finset.sum_le_sum hpt
  have hVm_le : ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) ≤ (E.k : ℝ) * E.A * E.v := by
    change E.Vm ≤ _
    have : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    rw [this]; exact mul_le_mul_of_nonneg_left E.vm_le_v E.kA_pos.le
  have hphi0_nn : 0 ≤ phi0 := by
    have : 0 < xiVal / M0 + M0 / 2 := by positivity [xiVal_pos]
    exact this.le.trans hp0
  have hband_bound : ∀ (ta tb : ℕ) (htb : 0 < tb) (htab : ta ≤ tb),
      ∑ j ∈ Finset.Ico 1 E.k,
        (if ((ta : ℝ) / (tb : ℝ)) * (E.k : ℝ) < (j : ℝ) then XSeq hn z (j - 1) else 0) ≤
      (E.k : ℝ) * E.A * min E.v ((1 - (ta : ℝ) / (tb : ℝ)) * E.s) := by
    intro ta tb htb htab
    have hfilt : ∑ j ∈ Finset.Ico 1 E.k,
        (if ((ta : ℝ) / (tb : ℝ)) * (E.k : ℝ) < (j : ℝ) then XSeq hn z (j - 1) else 0) =
        ∑ j ∈ (Finset.Ico 1 E.k).filter (fun j : ℕ => ((ta : ℝ) / (tb : ℝ)) * (E.k : ℝ) < (j : ℝ)),
          XSeq hn z (j - 1) := (Finset.sum_filter _ _).symm
    rw [hfilt]
    have hfl := sum_filter_gt_band_le (k := E.k) htb htab (fun j => XSeq hn z (j - 1))
      (fun j _ => XSeq_nonneg hn z (j - 1))
      (fun j hj => E.X_le_sA (by have := (Finset.mem_Ico.1 hj).2; omega))
      (mul_nonneg E.s_pos.le E.A_pos.le)
    refine hfl.trans ?_
    rw [mul_min_of_nonneg _ _ E.kA_pos.le]
    exact min_le_min hVm_le (le_of_eq (by ring))
  have hb1_sum := hband_bound 3 5 (by norm_num) (by norm_num)
  have hb2_sum := hband_bound 17 20 (by norm_num) (by norm_num)
  have hb3_sum := hband_bound 19 20 (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 2 / 5 by push_cast; norm_num] at hb1_sum
  rw [show (1 : ℝ) - ((17 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = 3 / 20 by push_cast; norm_num] at hb2_sum
  rw [show (1 : ℝ) - ((19 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = 1 / 20 by push_cast; norm_num] at hb3_sum
  obtain ⟨_, he2, he3⟩ := E.eta_weighted_sums_w
  have heta_comb : ∑ j ∈ Finset.Ico 1 E.k,
      (mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) * etaSeq hn z j ≤
      (E.k : ℝ) * E.A * (mug * E.dVeff + nug * ((1 - E.rho) * E.e)) := by
    have hsplit : ∑ j ∈ Finset.Ico 1 E.k,
        (mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) * etaSeq hn z j =
        mug * (∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j) +
          nug * (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left he3 hmug, mul_le_mul_of_nonneg_left he2 hnug.le]
  have hdel_comb := mul_le_mul_of_nonneg_left E.sum_delta_shift_ge
    (by positivity [kapVal_pos] : 0 ≤ kapVal / (2 * M3))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum
  have hm0 := mul_le_mul_of_nonneg_left hVm_le hphi0_nn
  have hm1 := mul_le_mul_of_nonneg_left hb1_sum (sub_nonneg.2 hphi01)
  have hm2 := mul_le_mul_of_nonneg_left hb2_sum (sub_nonneg.2 hphi12)
  have hm3 := mul_le_mul_of_nonneg_left hb3_sum (sub_nonneg.2 hphi23)
  dsimp [p1, p2, p3] at hsum
  have htot : ∑ j ∈ Finset.Ico 1 E.k, |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| ≤
      (E.k : ℝ) * E.A *
        (mug * E.dVeff + nug * ((1 - E.rho) * E.e) + phi0 * E.v +
          (phi1 - phi0) * min E.v ((2 / 5 : ℝ) * E.s) +
          (phi2 - phi1) * min E.v ((3 / 20 : ℝ) * E.s) +
          (phi3 - phi2) * min E.v ((1 / 20 : ℝ) * E.s) -
          (kapVal / (2 * M3)) * max 0 (E.dV - E.t / (E.k : ℝ))) := by
    have hrw_tot : phi0 * ((E.k : ℝ) * E.A * E.v) +
        (phi1 - phi0) * ((E.k : ℝ) * E.A * min E.v ((2 / 5 : ℝ) * E.s)) +
        (phi2 - phi1) * ((E.k : ℝ) * E.A * min E.v ((3 / 20 : ℝ) * E.s)) +
        (phi3 - phi2) * ((E.k : ℝ) * E.A * min E.v ((1 / 20 : ℝ) * E.s)) +
        (E.k : ℝ) * E.A * (mug * E.dVeff + nug * ((1 - E.rho) * E.e)) -
        (kapVal / (2 * M3)) * ((E.k : ℝ) * E.A * max 0 (E.dV - E.t / (E.k : ℝ))) =
        (E.k : ℝ) * E.A *
          (mug * E.dVeff + nug * ((1 - E.rho) * E.e) + phi0 * E.v +
            (phi1 - phi0) * min E.v ((2 / 5 : ℝ) * E.s) +
            (phi2 - phi1) * min E.v ((3 / 20 : ℝ) * E.s) +
            (phi3 - phi2) * min E.v ((1 / 20 : ℝ) * E.s) -
            (kapVal / (2 * M3)) * max 0 (E.dV - E.t / (E.k : ℝ))) := by ring
    exact hsum.trans ((sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add hm0 hm1) hm2) hm3) heta_comb) hdel_comb).trans_eq hrw_tot)
  unfold L1
  calc (1 / ((E.k : ℝ) * E.A)) *
        ∑ j ∈ Finset.Ico 1 E.k, |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|
      ≤ (1 / ((E.k : ℝ) * E.A)) * ((E.k : ℝ) * E.A *
          (mug * E.dVeff + nug * ((1 - E.rho) * E.e) + phi0 * E.v +
            (phi1 - phi0) * min E.v ((2 / 5 : ℝ) * E.s) +
            (phi2 - phi1) * min E.v ((3 / 20 : ℝ) * E.s) +
            (phi3 - phi2) * min E.v ((1 / 20 : ℝ) * E.s) -
            (kapVal / (2 * M3)) * max 0 (E.dV - E.t / (E.k : ℝ)))) :=
        mul_le_mul_of_nonneg_left htot (one_div_nonneg.2 E.kA_pos.le)
    _ = _ := by rw [← mul_assoc, one_div_mul_cancel E.kA_pos.ne', one_mul]

/-! ### Second Moment Identities and 3-Band AM–GM Envelope -/

/-- Normalized second moment `m_2 = M_2 / (k^2 A)`. -/
noncomputable def m2 : ℝ := E.M2 / ((E.k : ℝ) ^ 2 * E.A)

noncomputable def W1 : ℝ := ∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j
noncomputable def V1 : ℝ := ∑ j ∈ Finset.range E.k, (j : ℝ) * XSeq hn z j
noncomputable def V1m : ℝ := ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * XSeq hn z (j - 1)
noncomputable def v1 : ℝ := E.V1 / ((E.k : ℝ) ^ 2 * E.A)
noncomputable def dV1 : ℝ := (E.V1 - rVal * E.W1) / ((E.k : ℝ) ^ 2 * E.A)

/-- Normalized second radial defect `L_2 = (1 / (k^2 A)) ∑_{1 ≤ j < k} j |j a_j - r X_{j-1}|`. -/
noncomputable def L2 : ℝ :=
  (1 / ((E.k : ℝ) ^ 2 * E.A)) *
    ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|

theorem M2_eq_Ico : E.M2 = ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) ^ 2 * aSeq hn z j := by
  unfold M2
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]
    have := E.hk2; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; simp

theorem m1_sq_le_m2 : E.m1 ^ 2 ≤ E.m2 := by
  have hA_sum : ∑ j ∈ Finset.range E.k, aSeq hn z j = E.A := by
    unfold A ASeq
    have hk : E.k - 1 + 1 = E.k := by have := E.hk2; omega
    rw [hk]
  have hcs := TruthMines.Core.Analysis.weighted_sum_sq_le (Finset.range E.k)
    (fun j => aSeq hn z j) (fun j => (j : ℝ)) (fun j _ => aSeq_nonneg hn z j)
  have h1 : ∑ j ∈ Finset.range E.k, aSeq hn z j * (j : ℝ) = E.M := by
    unfold M; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ j ∈ Finset.range E.k, aSeq hn z j * (j : ℝ) ^ 2 = E.M2 := by
    unfold M2; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hA_sum, h1, h2] at hcs
  unfold m1 m2
  have hk2A : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos E.kA_pos) hk2A]
  nlinarith [E.A_pos, sq_nonneg (E.k : ℝ)]

theorem m2_le_m1 : E.m2 ≤ E.m1 := by
  unfold m2 m1 M2 M
  have hk2A : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  rw [div_le_div_iff₀ hk2A E.kA_pos]
  have hle : ∑ j ∈ Finset.range E.k, (j : ℝ) ^ 2 * aSeq hn z j ≤
      (E.k : ℝ) * ∑ j ∈ Finset.range E.k, (j : ℝ) * aSeq hn z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : (j : ℝ) ≤ (E.k : ℝ) := by exact_mod_cast (Finset.mem_range.1 hj).le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (aSeq_nonneg hn z j)]
  nlinarith [E.kA_pos]

theorem M2_W1_W_eq : E.M2 + 2 * E.W1 + E.W = (E.k : ℝ) ^ 2 * E.A := by
  have hgen : ∀ m, 1 ≤ m →
      (∑ j ∈ Finset.range m, (j : ℝ) ^ 2 * aSeq hn z j) +
        2 * (∑ j ∈ Finset.range m, (j : ℝ) * ASeq hn z j) +
        (∑ j ∈ Finset.range m, ASeq hn z j) = (m : ℝ) ^ 2 * ASeq hn z (m - 1) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [ASeq_zero]
      | succ q =>
        have h1 := ih (by omega); simp only [Nat.add_sub_cancel] at h1 ⊢
        rw [Finset.sum_range_succ (f := fun j => (j : ℝ) ^ 2 * aSeq hn z j),
            Finset.sum_range_succ (f := fun j => (j : ℝ) * ASeq hn z j),
            Finset.sum_range_succ (f := fun j => ASeq hn z j)]
        have hAs := ASeq_succ hn z q
        push_cast at h1 ⊢
        linear_combination h1 - ((q : ℝ) + 1) ^ 2 * hAs
  exact hgen E.k (by have := E.hk2; omega)

theorem dV1_bounds : 0 ≤ E.dV1 ∧ E.dV1 ≤ min (E.t / 2) E.dV := by
  have hk2A : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  have hdiff : E.V1 - rVal * E.W1 = ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j := by
    unfold V1 W1 deltaSeq
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold dV1
  rw [hdiff]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg j)
    (by linarith [(E.hdel j (Finset.mem_range.1 hj)).1, rVal_lt_one])) hk2A.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hk2A]
    have hsumj : 2 * ∑ j ∈ Finset.range E.k, (j : ℝ) ≤ (E.k : ℝ) ^ 2 := by
      have hid : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        intro m; induction m with
        | zero => simp
        | succ p ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
      rw [hid E.k]; nlinarith [E.kR_pos]
    calc ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j
        ≤ ∑ j ∈ Finset.range E.k, (j : ℝ) * (E.t * E.A) :=
          Finset.sum_le_sum fun j hj => by
            rw [E.tA_eq]
            exact mul_le_mul_of_nonneg_left (E.hdel j (Finset.mem_range.1 hj)).2 (Nat.cast_nonneg j)
      _ = (∑ j ∈ Finset.range E.k, (j : ℝ)) * (E.t * E.A) := by rw [← Finset.sum_mul]
      _ ≤ ((E.k : ℝ) ^ 2 / 2) * (E.t * E.A) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg E.t_pos.le E.A_pos.le)
      _ = (E.t / 2) * ((E.k : ℝ) ^ 2 * E.A) := by ring
  · rw [div_le_iff₀ hk2A]
    have hsum_del : ∑ j ∈ Finset.range E.k, deltaSeq hn z j = (E.k : ℝ) * E.A * E.dV := by
      rw [← E.V_sub_rW_eq]; unfold dV; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    calc ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j
        ≤ ∑ j ∈ Finset.range E.k, (E.k : ℝ) * deltaSeq hn z j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_range.1 hj).le)
            (by linarith [(E.hdel j (Finset.mem_range.1 hj)).1, rVal_lt_one])
      _ = (E.k : ℝ) * ∑ j ∈ Finset.range E.k, deltaSeq hn z j := by rw [← Finset.mul_sum]
      _ = E.dV * ((E.k : ℝ) ^ 2 * E.A) := by rw [hsum_del]; ring

theorem v1_nonneg : 0 ≤ E.v1 :=
  div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) (XSeq_nonneg hn z j))
    (mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos).le

theorem V1m_le_V1 : E.V1m ≤ E.V1 := by
  unfold V1m V1
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]
    have := E.hk2; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; simp only [Nat.cast_zero, zero_mul, zero_add]
  exact Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (E.hXmono j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2) (Nat.cast_nonneg j)

theorem V1_sub_V1m_eq : E.V1 - E.V1m = (E.k : ℝ) * E.A * (E.s - E.v) := by
  have htel : ∀ m, 1 ≤ m →
      (∑ j ∈ Finset.range m, (j : ℝ) * XSeq hn z j) -
        (∑ j ∈ Finset.Ico 1 m, (j : ℝ) * XSeq hn z (j - 1)) =
        (m : ℝ) * XSeq hn z (m - 1) - ∑ j ∈ Finset.range m, XSeq hn z j := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp
      | succ q =>
        have h1 := ih (by omega); simp only [Nat.add_sub_cancel] at h1 ⊢
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [show q + 1 + 1 = q + 2 from rfl,
            Finset.sum_range_succ (f := fun j => (j : ℝ) * XSeq hn z j) (q + 1),
            Finset.sum_range_succ (f := fun j => XSeq hn z j) (q + 1),
            hIco, Finset.sum_insert (by simp), Nat.add_sub_cancel]
        push_cast at h1 ⊢
        linarith
  have hk := htel E.k (by have := E.hk2; omega)
  change E.V1 - E.V1m = (E.k : ℝ) * E.X - E.V at hk
  have hV : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  rw [hk, E.X_eq_sA, hV]; ring

theorem v1_le : E.v1 ≤ rVal * (1 - E.m2) / 2 + E.dV1 := by
  have hk2A : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  have hW_nn : 0 ≤ E.W := Finset.sum_nonneg fun j _ => (ASeq_pos hn z j).le
  have h2W1 : 2 * E.W1 ≤ (E.k : ℝ) ^ 2 * E.A - E.M2 := by linarith [E.M2_W1_W_eq]
  have hv1_eq : E.v1 = rVal * (E.W1 / ((E.k : ℝ) ^ 2 * E.A)) + E.dV1 := by
    unfold v1 dV1; field_simp [hk2A.ne']; ring
  rw [hv1_eq]
  have hw1_le : E.W1 / ((E.k : ℝ) ^ 2 * E.A) ≤ (1 - E.m2) / 2 := by
    unfold m2
    rw [div_le_iff₀ hk2A]
    have : (1 - E.M2 / ((E.k : ℝ) ^ 2 * E.A)) / 2 * ((E.k : ℝ) ^ 2 * E.A) =
        ((E.k : ℝ) ^ 2 * E.A - E.M2) / 2 := by
      have hk_ne := E.kR_pos.ne'; have hA_ne := E.A_pos.ne'; field_simp [hk_ne, hA_ne]
    rw [this]; linarith
  have hmul_r : rVal * (E.W1 / ((E.k : ℝ) ^ 2 * E.A)) ≤ rVal * (1 - E.m2) / 2 :=
    (mul_le_mul_of_nonneg_left hw1_le rVal_pos.le).trans_eq (by ring)
  exact add_le_add hmul_r le_rfl

theorem abs_m2_sub_rv1_le : |E.m2 - rVal * E.v1| ≤ rVal * (E.s - E.v) / (E.k : ℝ) + E.L2 := by
  have hk2A : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  have hdiff : E.m2 - rVal * E.v1 =
      (1 / ((E.k : ℝ) ^ 2 * E.A)) *
        (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))) -
        rVal * (E.s - E.v) / (E.k : ℝ) := by
    have hsum : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) =
        E.M2 - rVal * E.V1m := by
      rw [E.M2_eq_Ico]; unfold V1m
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    have hV1m : E.V1m = E.V1 - (E.k : ℝ) * E.A * (E.s - E.v) := by linarith [E.V1_sub_V1m_eq]
    rw [hV1m]; unfold m2 v1
    field_simp [E.kR_pos.ne', E.A_pos.ne']; ring
  rw [hdiff]
  have habs : |∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))| ≤
      ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
  have hmul := mul_le_mul_of_nonneg_left habs (one_div_nonneg.2 hk2A.le)
  have hsv_nn : 0 ≤ rVal * (E.s - E.v) / (E.k : ℝ) :=
    div_nonneg (mul_nonneg rVal_pos.le (sub_nonneg.2 E.v_le_s)) E.kR_pos.le
  calc |(1 / ((E.k : ℝ) ^ 2 * E.A)) *
          (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))) -
          rVal * (E.s - E.v) / (E.k : ℝ)|
      ≤ |(1 / ((E.k : ℝ) ^ 2 * E.A)) *
          (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)))| +
          |rVal * (E.s - E.v) / (E.k : ℝ)| := abs_sub _ _
    _ = (1 / ((E.k : ℝ) ^ 2 * E.A)) *
          |∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))| +
          rVal * (E.s - E.v) / (E.k : ℝ) := by
        rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 hk2A.le), abs_of_nonneg hsv_nn]
    _ ≤ E.L2 + rVal * (E.s - E.v) / (E.k : ℝ) := add_le_add hmul le_rfl
    _ = _ := add_comm _ _

theorem L2_le_cs :
    E.L2 ≤ Real.sqrt (E.v1 * (2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e)) := by
  have hk2A : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  have hcs := weighted_cs_div_sq (Finset.Ico 1 E.k)
    (fun j => (j : ℝ) * XSeq hn z (j - 1))
    (fun j => (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|)
    (fun j hj => mul_pos (by exact_mod_cast (Finset.mem_Ico.1 hj).1)
      (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)))
  have hrhs_rew : ∑ j ∈ Finset.Ico 1 E.k,
      ((j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|) ^ 2 /
        ((j : ℝ) * XSeq hn z (j - 1)) =
      ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) *
        (((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_ne : (j : ℝ) ≠ 0 := (by exact_mod_cast (Finset.mem_Ico.1 hj).1 : (0 : ℝ) < (j : ℝ)).ne'
    rw [mul_pow, sq_abs]
    field_simp [hj_ne]
  rw [hrhs_rew] at hcs
  have hsum2_le : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) *
      (((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) ≤
      (E.k : ℝ) ^ 2 * E.A * (2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e) := by
    calc ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) *
          (((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1))
        ≤ ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) *
            (2 * xiVal * XSeq hn z (j - 1) + 2 * (j : ℝ) * etaSeq hn z j) := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j)
          obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
          have hr1 := E.hR1 j hj1 hjk
          have hdel_nn : 0 ≤ kapVal * deltaSeq hn z (j - 1) :=
            mul_nonneg kapVal_pos.le (by linarith [(E.hdel (j - 1) (by omega)).1, rVal_lt_one])
          exact (sub_add_eq_add_sub (2 * xiVal * XSeq hn z (j - 1)) _ _ ▸ hr1).trans (sub_le_self _ hdel_nn)
      _ ≤ 2 * xiVal * E.V1 + 2 * (E.k : ℝ) * (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j) := by
          have hsplit : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) *
              (2 * xiVal * XSeq hn z (j - 1) + 2 * (j : ℝ) * etaSeq hn z j) =
              2 * xiVal * E.V1m + 2 * ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * ((j : ℝ) * etaSeq hn z j) := by
            unfold V1m
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hsplit]
          have h1 := mul_le_mul_of_nonneg_left E.V1m_le_V1 (by positivity [xiVal_pos] : 0 ≤ 2 * xiVal)
          have h2 : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * ((j : ℝ) * etaSeq hn z j) ≤
              (E.k : ℝ) * ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.mem_Ico.1 hj).2.le)
              (mul_nonneg (Nat.cast_nonneg j) (E.heta_nn j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2))
          exact add_le_add h1 ((mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
      _ ≤ (E.k : ℝ) ^ 2 * E.A * (2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e) := by
          have hV1 : E.V1 = (E.k : ℝ) ^ 2 * E.A * E.v1 := by unfold v1; exact (mul_div_cancel₀ _ hk2A.ne').symm
          have he2 := mul_le_mul_of_nonneg_left E.eta_weighted_sums_w.2.1 (by positivity [E.kR_pos] : 0 ≤ 2 * (E.k : ℝ))
          rw [hV1]
          exact (add_le_add le_rfl he2).trans_eq (by ring)
  have harg_nn : 0 ≤ E.v1 * (2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e) :=
    mul_nonneg E.v1_nonneg (add_nonneg (mul_nonneg (by positivity [xiVal_pos]) E.v1_nonneg)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.2 E.rho_mem.2)) E.e_bounds.1))
  have hsq : E.L2 ^ 2 ≤ (Real.sqrt (E.v1 * (2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e))) ^ 2 := by
    rw [Real.sq_sqrt harg_nn]
    unfold L2
    have hV1m_le : (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * XSeq hn z (j - 1)) ≤
        (E.k : ℝ) ^ 2 * E.A * E.v1 :=
      E.V1m_le_V1.trans_eq (by unfold v1; exact (mul_div_cancel₀ _ hk2A.ne').symm)
    have hsum2_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) *
        (((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) :=
      Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg j) (div_nonneg (sq_nonneg _)
        (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).le)
    have hprod : (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|) ^ 2 ≤
        ((E.k : ℝ) ^ 2 * E.A * E.v1) *
          ((E.k : ℝ) ^ 2 * E.A * (2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e)) :=
      hcs.trans (mul_le_mul hV1m_le hsum2_le hsum2_nn (mul_nonneg hk2A.le E.v1_nonneg))
    calc ((1 / ((E.k : ℝ) ^ 2 * E.A)) *
            ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|) ^ 2
        = (1 / ((E.k : ℝ) ^ 2 * E.A)) ^ 2 *
            (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|) ^ 2 := by ring
      _ ≤ (1 / ((E.k : ℝ) ^ 2 * E.A)) ^ 2 *
            (((E.k : ℝ) ^ 2 * E.A * E.v1) *
              ((E.k : ℝ) ^ 2 * E.A * (2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e))) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = _ := by have hk_ne := E.kR_pos.ne'; have hA_ne := E.A_pos.ne'; field_simp [hk_ne, hA_ne]
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg _) hsq

/-- Parameterized 3-band `(13/20, 22/25, 1)` piecewise AM–GM upper bound on `L_2`. -/
theorem L2_le_amgm3 {mug nug M0 M1 M2 phi0 phi1 phi2 : ℝ}
    (hmug : 0 ≤ mug) (hnug : 0 < nug)
    (hM0 : 0 < M0) (hM01 : M0 ≤ M1) (hM12 : M1 ≤ M2)
    (hphi01 : phi0 ≤ phi1) (hphi12 : phi1 ≤ phi2)
    (hp0 : xiVal / M0 + M0 / 2 ≤ phi0) (hp1 : xiVal / M1 + M1 / 2 ≤ phi1)
    (hp2 : xiVal / M2 + M2 / 2 ≤ phi2)
    (hb0 : 169 ≤ 20 * M0 * (7 * mug + 13 * nug))
    (hb1 : 484 ≤ 25 * M1 * (3 * mug + 22 * nug))
    (hb2 : 1 ≤ M2 * nug) :
    E.L2 ≤ mug * E.dVeff + nug * ((1 - E.rho) * E.e) + phi0 * E.v1 +
      (phi1 - phi0) * min E.v1 ((7 / 20 : ℝ) * E.s) +
      (phi2 - phi1) * min E.v1 ((3 / 25 : ℝ) * E.s) := by
  have hk2A : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  have hM1 : 0 < M1 := hM0.trans_le hM01
  have hM2 : 0 < M2 := hM1.trans_le hM12
  let p1 : ℕ → Prop := fun j => ((13 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) * (E.k : ℝ) < (j : ℝ)
  let p2 : ℕ → Prop := fun j => ((22 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) * (E.k : ℝ) < (j : ℝ)
  classical
  have hpt : ∀ j ∈ Finset.Ico 1 E.k,
      (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| ≤
        (phi0 * ((j : ℝ) * XSeq hn z (j - 1)) +
          (phi1 - phi0) * (if p1 j then (j : ℝ) * XSeq hn z (j - 1) else 0) +
          (phi2 - phi1) * (if p2 j then (j : ℝ) * XSeq hn z (j - 1) else 0)) +
        (E.k : ℝ) * ((mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) * etaSeq hn z j) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj_le_k : (j : ℝ) ≤ (E.k : ℝ) := by exact_mod_cast hjk.le
    have hk_sub_nn : (0 : ℝ) ≤ (E.k : ℝ) - (j : ℝ) := sub_nonneg.2 hj_le_k
    have hx_nn : 0 ≤ (j : ℝ) * XSeq hn z (j - 1) := mul_nonneg hjR (XSeq_nonneg hn z (j - 1))
    have heta_nn : 0 ≤ etaSeq hn z j := E.heta_nn j hj1 hjk
    have hdel_nn : 0 ≤ deltaSeq hn z (j - 1) := by
      linarith [(E.hdel (j - 1) (by omega)).1, rVal_lt_one]
    by_cases h1 : p1 j
    · by_cases h2 : p2 j
      · -- Band 2: (22/25) k < j < k
        have heta_c : (j : ℝ) * ((j : ℝ) / M2) ≤
            (E.k : ℝ) * (mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) := by
          have h1' : (j : ℝ) * ((j : ℝ) / M2) ≤ (E.k : ℝ) * ((j : ℝ) / M2) :=
            mul_le_mul_of_nonneg_right hj_le_k (div_nonneg hjR hM2.le)
          refine h1'.trans (mul_le_mul_of_nonneg_left ?_ E.kR_pos.le)
          rw [div_le_iff₀ hM2]
          have hjn : (j : ℝ) ≤ (j : ℝ) * (M2 * nug) := le_mul_of_one_le_right hjR hb2
          have hm_nn : 0 ≤ (M2 * mug) * ((E.k : ℝ) - (j : ℝ)) :=
            mul_nonneg (mul_nonneg hM2.le hmug) hk_sub_nn
          linarith
        have ham := mul_le_mul_of_nonneg_left (E.abs_radial_le_amgm hj1 hjk hM2) hjR
        have hk_drop : 0 ≤ (j : ℝ) * ((kapVal / (2 * M2)) * deltaSeq hn z (j - 1)) := by
          positivity [kapVal_pos]
        simp only [h1, h2, ↓reduceIte]
        have hphi_x := mul_le_mul_of_nonneg_right hp2 hx_nn
        have heta_x := (mul_le_mul_of_nonneg_right heta_c heta_nn).trans_eq (mul_assoc _ _ _)
        have hrew_l : (j : ℝ) * ((xiVal / M2 + M2 / 2) * XSeq hn z (j - 1) +
            ((j : ℝ) / M2) * etaSeq hn z j - (kapVal / (2 * M2)) * deltaSeq hn z (j - 1)) =
            (xiVal / M2 + M2 / 2) * ((j : ℝ) * XSeq hn z (j - 1)) +
              ((j : ℝ) * ((j : ℝ) / M2)) * etaSeq hn z j -
              (j : ℝ) * ((kapVal / (2 * M2)) * deltaSeq hn z (j - 1)) := by ring
        have hrew_r : phi0 * ((j : ℝ) * XSeq hn z (j - 1)) +
            (phi1 - phi0) * ((j : ℝ) * XSeq hn z (j - 1)) +
            (phi2 - phi1) * ((j : ℝ) * XSeq hn z (j - 1)) =
            phi2 * ((j : ℝ) * XSeq hn z (j - 1)) := by ring
        rw [hrew_l] at ham
        rw [hrew_r]
        exact (ham.trans (sub_le_self _ hk_drop)).trans (add_le_add hphi_x heta_x)
      · -- Band 1: (13/20) k < j ≤ (22/25) k
        have hj_ub : (j : ℝ) ≤ (22 / 25 : ℝ) * (E.k : ℝ) := by
          dsimp [p2] at h2; norm_num at h2; linarith
        have heta_c : (j : ℝ) * ((j : ℝ) / M1) ≤
            (E.k : ℝ) * (mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) := by
          have h1' : (j : ℝ) * ((j : ℝ) / M1) ≤ ((22 / 25 : ℝ) * (E.k : ℝ)) * ((j : ℝ) / M1) :=
            mul_le_mul_of_nonneg_right hj_ub (div_nonneg hjR hM1.le)
          refine h1'.trans ?_
          have hrew : ((22 / 25 : ℝ) * (E.k : ℝ)) * ((j : ℝ) / M1) =
              (E.k : ℝ) * ((22 * (j : ℝ)) / (25 * M1)) := by ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_ E.kR_pos.le
          rw [div_le_iff₀ (by positivity)]
          have h22 : 3 * (j : ℝ) ≤ 22 * ((E.k : ℝ) - (j : ℝ)) := by linarith
          have hm22 := mul_le_mul_of_nonneg_left h22 (mul_nonneg (by positivity : (0 : ℝ) ≤ 25 * M1) hmug)
          have hb22 := mul_le_mul_of_nonneg_right hb1 hjR
          linarith
        have ham := mul_le_mul_of_nonneg_left (E.abs_radial_le_amgm hj1 hjk hM1) hjR
        have hk_drop : 0 ≤ (j : ℝ) * ((kapVal / (2 * M1)) * deltaSeq hn z (j - 1)) := by
          positivity [kapVal_pos]
        simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
        have hphi_x := mul_le_mul_of_nonneg_right hp1 hx_nn
        have heta_x := (mul_le_mul_of_nonneg_right heta_c heta_nn).trans_eq (mul_assoc _ _ _)
        have hrew_l : (j : ℝ) * ((xiVal / M1 + M1 / 2) * XSeq hn z (j - 1) +
            ((j : ℝ) / M1) * etaSeq hn z j - (kapVal / (2 * M1)) * deltaSeq hn z (j - 1)) =
            (xiVal / M1 + M1 / 2) * ((j : ℝ) * XSeq hn z (j - 1)) +
              ((j : ℝ) * ((j : ℝ) / M1)) * etaSeq hn z j -
              (j : ℝ) * ((kapVal / (2 * M1)) * deltaSeq hn z (j - 1)) := by ring
        have hrew_r : phi0 * ((j : ℝ) * XSeq hn z (j - 1)) +
            (phi1 - phi0) * ((j : ℝ) * XSeq hn z (j - 1)) =
            phi1 * ((j : ℝ) * XSeq hn z (j - 1)) := by ring
        rw [hrew_l] at ham
        rw [hrew_r]
        exact (ham.trans (sub_le_self _ hk_drop)).trans (add_le_add hphi_x heta_x)
    · -- Band 0: j ≤ (13/20) k
      have hn2 : ¬ p2 j := fun h2 => h1 (lt_trans (by push_cast; linarith [E.kR_pos]) h2)
      have hj_ub : (j : ℝ) ≤ (13 / 20 : ℝ) * (E.k : ℝ) := by
        dsimp [p1] at h1; norm_num at h1; linarith
      have heta_c : (j : ℝ) * ((j : ℝ) / M0) ≤
          (E.k : ℝ) * (mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) := by
        have h1' : (j : ℝ) * ((j : ℝ) / M0) ≤ ((13 / 20 : ℝ) * (E.k : ℝ)) * ((j : ℝ) / M0) :=
          mul_le_mul_of_nonneg_right hj_ub (div_nonneg hjR hM0.le)
        refine h1'.trans ?_
        have hrew : ((13 / 20 : ℝ) * (E.k : ℝ)) * ((j : ℝ) / M0) =
            (E.k : ℝ) * ((13 * (j : ℝ)) / (20 * M0)) := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ E.kR_pos.le
        rw [div_le_iff₀ (by positivity)]
        have h13 : 7 * (j : ℝ) ≤ 13 * ((E.k : ℝ) - (j : ℝ)) := by linarith
        have hm13 := mul_le_mul_of_nonneg_left h13 (mul_nonneg (by positivity : (0 : ℝ) ≤ 20 * M0) hmug)
        have hb13 := mul_le_mul_of_nonneg_right hb0 hjR
        linarith
      have ham := mul_le_mul_of_nonneg_left (E.abs_radial_le_amgm hj1 hjk hM0) hjR
      have hk_drop : 0 ≤ (j : ℝ) * ((kapVal / (2 * M0)) * deltaSeq hn z (j - 1)) := by
        positivity [kapVal_pos]
      simp only [h1, hn2, ↓reduceIte, mul_zero, add_zero]
      have hphi_x := mul_le_mul_of_nonneg_right hp0 hx_nn
      have heta_x := (mul_le_mul_of_nonneg_right heta_c heta_nn).trans_eq (mul_assoc _ _ _)
      have hrew_l : (j : ℝ) * ((xiVal / M0 + M0 / 2) * XSeq hn z (j - 1) +
          ((j : ℝ) / M0) * etaSeq hn z j - (kapVal / (2 * M0)) * deltaSeq hn z (j - 1)) =
          (xiVal / M0 + M0 / 2) * ((j : ℝ) * XSeq hn z (j - 1)) +
            ((j : ℝ) * ((j : ℝ) / M0)) * etaSeq hn z j -
            (j : ℝ) * ((kapVal / (2 * M0)) * deltaSeq hn z (j - 1)) := by ring
      rw [hrew_l] at ham
      exact (ham.trans (sub_le_self _ hk_drop)).trans (add_le_add hphi_x heta_x)
  have hsum := Finset.sum_le_sum hpt
  have hV1m_le : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * XSeq hn z (j - 1) ≤
      (E.k : ℝ) ^ 2 * E.A * E.v1 :=
    E.V1m_le_V1.trans_eq (by unfold v1; exact (mul_div_cancel₀ _ hk2A.ne').symm)
  have hphi0_nn : 0 ≤ phi0 := by
    have : 0 < xiVal / M0 + M0 / 2 := by positivity [xiVal_pos]
    exact this.le.trans hp0
  have hband_bound : ∀ (ta tb : ℕ) (htb : 0 < tb) (htab : ta ≤ tb),
      ∑ j ∈ Finset.Ico 1 E.k,
        (if ((ta : ℝ) / (tb : ℝ)) * (E.k : ℝ) < (j : ℝ) then (j : ℝ) * XSeq hn z (j - 1) else 0) ≤
      (E.k : ℝ) ^ 2 * E.A * min E.v1 ((1 - (ta : ℝ) / (tb : ℝ)) * E.s) := by
    intro ta tb htb htab
    have hfilt : ∑ j ∈ Finset.Ico 1 E.k,
        (if ((ta : ℝ) / (tb : ℝ)) * (E.k : ℝ) < (j : ℝ) then (j : ℝ) * XSeq hn z (j - 1) else 0) =
        ∑ j ∈ (Finset.Ico 1 E.k).filter (fun j : ℕ => ((ta : ℝ) / (tb : ℝ)) * (E.k : ℝ) < (j : ℝ)),
          ((j : ℝ) * XSeq hn z (j - 1)) := (Finset.sum_filter _ _).symm
    rw [hfilt]
    have hfl := sum_filter_gt_band_le (k := E.k) htb htab
      (fun j => (j : ℝ) * XSeq hn z (j - 1))
      (fun j _ => mul_nonneg (Nat.cast_nonneg j) (XSeq_nonneg hn z (j - 1)))
      (fun j hj => by
        have hjk := (Finset.mem_Ico.1 hj).2
        have hj_le : (j : ℝ) ≤ (E.k : ℝ) := by exact_mod_cast hjk.le
        exact mul_le_mul hj_le (E.X_le_sA (by omega)) (XSeq_nonneg hn z (j - 1)) E.kR_pos.le)
      (by positivity [E.kR_pos, E.s_pos, E.A_pos])
    refine hfl.trans ?_
    rw [mul_min_of_nonneg _ _ hk2A.le]
    exact min_le_min hV1m_le (le_of_eq (by ring))
  have hb1_sum := hband_bound 13 20 (by norm_num) (by norm_num)
  have hb2_sum := hband_bound 22 25 (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - ((13 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = 7 / 20 by push_cast; norm_num] at hb1_sum
  rw [show (1 : ℝ) - ((22 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) = 3 / 25 by push_cast; norm_num] at hb2_sum
  obtain ⟨_, he2, he3⟩ := E.eta_weighted_sums_w
  have heta_comb : ∑ j ∈ Finset.Ico 1 E.k,
      (E.k : ℝ) * ((mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) * etaSeq hn z j) ≤
      (E.k : ℝ) ^ 2 * E.A * (mug * E.dVeff + nug * ((1 - E.rho) * E.e)) := by
    rw [← Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.Ico 1 E.k,
        (mug * ((E.k : ℝ) - (j : ℝ)) + nug * (j : ℝ)) * etaSeq hn z j =
        mug * (∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j) +
          nug * (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h1 : mug * (∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (j : ℝ)) * etaSeq hn z j) +
        nug * (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j) ≤
        (E.k : ℝ) * E.A * (mug * E.dVeff + nug * ((1 - E.rho) * E.e)) := by
      nlinarith [mul_le_mul_of_nonneg_left he3 hmug, mul_le_mul_of_nonneg_left he2 hnug.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 E.kR_pos.le]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hm0 := mul_le_mul_of_nonneg_left hV1m_le hphi0_nn
  have hm1 := mul_le_mul_of_nonneg_left hb1_sum (sub_nonneg.2 hphi01)
  have hm2 := mul_le_mul_of_nonneg_left hb2_sum (sub_nonneg.2 hphi12)
  dsimp [p1, p2] at hsum
  have htot : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)| ≤
      (E.k : ℝ) ^ 2 * E.A *
        (mug * E.dVeff + nug * ((1 - E.rho) * E.e) + phi0 * E.v1 +
          (phi1 - phi0) * min E.v1 ((7 / 20 : ℝ) * E.s) +
          (phi2 - phi1) * min E.v1 ((3 / 25 : ℝ) * E.s)) := by
    have hrw_tot : phi0 * ((E.k : ℝ) ^ 2 * E.A * E.v1) +
        (phi1 - phi0) * ((E.k : ℝ) ^ 2 * E.A * min E.v1 ((7 / 20 : ℝ) * E.s)) +
        (phi2 - phi1) * ((E.k : ℝ) ^ 2 * E.A * min E.v1 ((3 / 25 : ℝ) * E.s)) +
        (E.k : ℝ) ^ 2 * E.A * (mug * E.dVeff + nug * ((1 - E.rho) * E.e)) =
        (E.k : ℝ) ^ 2 * E.A *
          (mug * E.dVeff + nug * ((1 - E.rho) * E.e) + phi0 * E.v1 +
            (phi1 - phi0) * min E.v1 ((7 / 20 : ℝ) * E.s) +
            (phi2 - phi1) * min E.v1 ((3 / 25 : ℝ) * E.s)) := by ring
    exact hsum.trans ((add_le_add (add_le_add (add_le_add hm0 hm1) hm2) heta_comb).trans_eq hrw_tot)
  unfold L2
  calc (1 / ((E.k : ℝ) ^ 2 * E.A)) *
        ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * |(j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)|
      ≤ (1 / ((E.k : ℝ) ^ 2 * E.A)) * ((E.k : ℝ) ^ 2 * E.A *
          (mug * E.dVeff + nug * ((1 - E.rho) * E.e) + phi0 * E.v1 +
            (phi1 - phi0) * min E.v1 ((7 / 20 : ℝ) * E.s) +
            (phi2 - phi1) * min E.v1 ((3 / 25 : ℝ) * E.s))) :=
        mul_le_mul_of_nonneg_left htot (one_div_nonneg.2 hk2A.le)
    _ = _ := by rw [← mul_assoc, one_div_mul_cancel hk2A.ne', one_mul]

/-- Closed-form two-sided `m_2` bounds from `|m_2 - r v_1| ≤ b_2`. -/
theorem m2_bounds_of_b2 {b2 : ℝ} (hb2 : |E.m2 - rVal * E.v1| ≤ b2) :
    (rVal ^ 2 / (2 + rVal ^ 2)) * (1 - 1 / (E.k : ℝ)) - (2 / (2 + rVal ^ 2)) * b2 ≤ E.m2 ∧
    E.m2 ≤ (rVal ^ 2 / (2 + rVal ^ 2)) + (2 / (2 + rVal ^ 2)) * (rVal * E.dV1 + b2) := by
  have hk2A : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  have hden : 0 < 2 + rVal ^ 2 := by positivity
  have hr : 0 < rVal := rVal_pos
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.1 hb2
  have hid_div : E.m2 + 2 * (E.W1 / ((E.k : ℝ) ^ 2 * E.A)) + E.W / ((E.k : ℝ) ^ 2 * E.A) = 1 := by
    unfold m2
    have h := E.M2_W1_W_eq
    have hrew : E.M2 / ((E.k : ℝ) ^ 2 * E.A) + 2 * (E.W1 / ((E.k : ℝ) ^ 2 * E.A)) +
        E.W / ((E.k : ℝ) ^ 2 * E.A) =
        (E.M2 + 2 * E.W1 + E.W) / ((E.k : ℝ) ^ 2 * E.A) := by ring
    rw [hrew, h, div_self hk2A.ne']
  have hv1_eq : E.v1 = rVal * (E.W1 / ((E.k : ℝ) ^ 2 * E.A)) + E.dV1 := by
    unfold v1 dV1; field_simp [hk2A.ne']; ring
  have hW_bounds : 0 ≤ E.W / ((E.k : ℝ) ^ 2 * E.A) ∧ E.W / ((E.k : ℝ) ^ 2 * E.A) ≤ 1 / (E.k : ℝ) := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (ASeq_pos hn z j).le) hk2A.le, ?_⟩
    have hW_le : E.W ≤ (E.k : ℝ) * E.A := by
      have hM_nn : 0 ≤ E.M := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) (aSeq_nonneg hn z j)
      linarith [E.W_add_M]
    rw [div_le_div_iff₀ hk2A E.kR_pos]
    nlinarith [E.kR_pos]
  have hdV1_nn : 0 ≤ E.dV1 := E.dV1_bounds.1
  constructor
  · -- Lower bound: r v_1 ≤ m_2 + b_2 and 2 w_1 ≥ 1 - 1/k - m_2, while r * (2 w_1) = 2 v_1 - 2 dV_1 ≤ 2 v_1
    have h2w1 : 1 - 1 / (E.k : ℝ) - E.m2 ≤ 2 * (E.W1 / ((E.k : ℝ) ^ 2 * E.A)) := by linarith
    have hr2w1 : rVal ^ 2 * (1 - 1 / (E.k : ℝ) - E.m2) ≤ 2 * (rVal * E.v1) := by
      have h1 := mul_le_mul_of_nonneg_left h2w1 (sq_nonneg rVal)
      have h2 : rVal ^ 2 * (2 * (E.W1 / ((E.k : ℝ) ^ 2 * E.A))) = 2 * (rVal * E.v1) - 2 * rVal * E.dV1 := by
        rw [hv1_eq]; ring
      have h3 : 0 ≤ 2 * rVal * E.dV1 := by positivity
      linarith
    have hcomb : rVal ^ 2 * (1 - 1 / (E.k : ℝ)) - 2 * b2 ≤ E.m2 * (2 + rVal ^ 2) := by
      unfold rVal at hr2w1 hb_lo hb_hi ⊢
      linarith
    have hrew : (rVal ^ 2 / (2 + rVal ^ 2)) * (1 - 1 / (E.k : ℝ)) - (2 / (2 + rVal ^ 2)) * b2 =
        (rVal ^ 2 * (1 - 1 / (E.k : ℝ)) - 2 * b2) / (2 + rVal ^ 2) := by ring
    rw [hrew, div_le_iff₀ hden]
    exact hcomb
  · -- Upper bound: m_2 - b_2 ≤ r v_1 and 2 w_1 ≤ 1 - m_2, while 2 v_1 = r (2 w_1) + 2 dV_1
    have h2w1 : 2 * (E.W1 / ((E.k : ℝ) ^ 2 * E.A)) ≤ 1 - E.m2 := by linarith
    have hr2w1 : 2 * (rVal * E.v1) ≤ rVal ^ 2 * (1 - E.m2) + 2 * rVal * E.dV1 := by
      have h1 := mul_le_mul_of_nonneg_left h2w1 (sq_nonneg rVal)
      have h2 : 2 * (rVal * E.v1) = rVal ^ 2 * (2 * (E.W1 / ((E.k : ℝ) ^ 2 * E.A))) + 2 * rVal * E.dV1 := by
        rw [hv1_eq]; ring
      rw [h2]; exact add_le_add h1 le_rfl
    have hcomb : E.m2 * (2 + rVal ^ 2) ≤ rVal ^ 2 + 2 * (rVal * E.dV1 + b2) := by
      unfold rVal at hr2w1 hb_lo hb_hi ⊢
      linarith
    have hrew : (rVal ^ 2 / (2 + rVal ^ 2)) + (2 / (2 + rVal ^ 2)) * (rVal * E.dV1 + b2) =
        (rVal ^ 2 + 2 * (rVal * E.dV1 + b2)) / (2 + rVal ^ 2) := by ring
    rw [hrew, le_div_iff₀ hden]
    exact hcomb

/-! ### Coherence Floor and Chebyshev–Telescoping Discrete Gronwall Theorem -/

noncomputable def U : ℂ := USeq hn z E.k
noncomputable def h : ℝ := ‖E.U‖ / E.V

/-- Pre-escape vector coherence `c V_j ≤ ‖U_j‖` for all `1 ≤ j ≤ k` (`c = 193/200`). -/
theorem coherence_prefix : ∀ j, 1 ≤ j → j ≤ E.k → cVal * VSeq hn z j ≤ ‖USeq hn z j‖ := by
  intro j hj1 hjk
  induction j with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      unfold USeq VSeq
      rw [Finset.sum_range_one, Finset.sum_range_one, CSeq_zero, XSeq_zero, norm_one, mul_one]
      unfold cVal; norm_num
    | succ q =>
      set m := q + 1
      have hih := ih (by omega) (by omega : m ≤ E.k)
      have hXm_pos : 0 < XSeq hn z m := E.hXpos m (by omega)
      have hVm_pos : 0 < VSeq hn z m := by
        unfold VSeq
        have hge := Finset.single_le_sum (fun i _ => XSeq_nonneg hn z i)
          (Finset.mem_range.2 (by omega : 0 < m))
        rw [XSeq_zero] at hge; linarith
      have hc_pos := cVal_pos
      have hN2 : ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ≤ qVal * VSeq hn z m := by
        rw [biro_newton_second hn z E.hz0 m (by omega)]
        calc ‖∑ i ∈ Finset.range m, CSeq hn z i * powerSum z (m - i)‖
            ≤ ∑ i ∈ Finset.range m, ‖CSeq hn z i * powerSum z (m - i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range m, XSeq hn z i * qVal := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [norm_mul]
              have him := Finset.mem_range.1 hi
              exact mul_le_mul_of_nonneg_left
                (E.hS (m - i) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩))
                (norm_nonneg _)
          _ = qVal * VSeq hn z m := by rw [← Finset.sum_mul, mul_comm]; rfl
      set w := USeq hn z m * star (CSeq hn z m)
      have huv : w.re ^ 2 + w.im ^ 2 = ‖USeq hn z m‖ ^ 2 * XSeq hn z m ^ 2 := by
        have h1 : ‖USeq hn z m * star (CSeq hn z m)‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]; dsimp [w]; rw [Complex.normSq_apply]; ring
        rw [norm_mul, norm_star, mul_pow] at h1; exact h1.symm
      have hsq2 : ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 =
          4 * ‖USeq hn z m‖ ^ 2 + (m : ℝ) ^ 2 * XSeq hn z m ^ 2 - 4 * (m : ℝ) * w.re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        change _ = 4 * _ + (m : ℝ) ^ 2 * ‖CSeq hn z m‖ ^ 2 - _
        rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, w, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
          Complex.natCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hN2sq := pow_le_pow_left₀ (norm_nonneg _) hN2 2
      have hwre_pos : 0 < w.re := by
        by_contra hle; push Not at hle
        have h4m : 4 * (m : ℝ) * w.re ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h4U := pow_le_pow_left₀ (mul_nonneg hc_pos.le hVm_pos.le) hih 2
        have hq_lt : qVal ^ 2 < 4 * cVal ^ 2 := by unfold qVal cVal; norm_num
        nlinarith [mul_lt_mul_of_pos_right hq_lt (sq_pos_of_pos hVm_pos),
          show 0 ≤ (m : ℝ) ^ 2 * XSeq hn z m ^ 2 by positivity]
      have hwre_ge : cVal * ‖USeq hn z m‖ * XSeq hn z m ≤ w.re := by
        by_contra hlt; push Not at hlt
        have hre2 : w.re ^ 2 < (cVal * ‖USeq hn z m‖ * XSeq hn z m) ^ 2 :=
          sq_lt_sq' (by linarith) hlt
        have him2 : (1 - cVal ^ 2) * (‖USeq hn z m‖ ^ 2 * XSeq hn z m ^ 2) < w.im ^ 2 := by
          have : (cVal * ‖USeq hn z m‖ * XSeq hn z m) ^ 2 =
              cVal ^ 2 * (‖USeq hn z m‖ ^ 2 * XSeq hn z m ^ 2) := by ring
          linarith
        have halg : ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 * XSeq hn z m ^ 2 =
            ((m : ℝ) * XSeq hn z m ^ 2 - 2 * w.re) ^ 2 + 4 * w.im ^ 2 := by
          rw [hsq2]; nlinarith
        have hgt : 4 * (1 - cVal ^ 2) * (‖USeq hn z m‖ ^ 2 * XSeq hn z m ^ 2) <
            ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 * XSeq hn z m ^ 2 := by
          nlinarith [sq_nonneg ((m : ℝ) * XSeq hn z m ^ 2 - 2 * w.re)]
        have hgt2 : 4 * (1 - cVal ^ 2) * ‖USeq hn z m‖ ^ 2 <
            ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 :=
          lt_of_mul_lt_mul_right (by linarith) (sq_pos_of_pos hXm_pos).le
        have hU2 := pow_le_pow_left₀ (mul_nonneg hc_pos.le hVm_pos.le) hih 2
        have h1c : 0 ≤ 4 * (1 - cVal ^ 2) := by unfold cVal; norm_num
        have hlb : 4 * cVal ^ 2 * (1 - cVal ^ 2) * VSeq hn z m ^ 2 < (qVal * VSeq hn z m) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hU2 h1c; nlinarith
        nlinarith [mul_lt_mul_of_pos_right gate1_coherence (sq_pos_of_pos hVm_pos)]
      have hadd_sq : ‖USeq hn z (m + 1)‖ ^ 2 = ‖USeq hn z m‖ ^ 2 + XSeq hn z m ^ 2 + 2 * w.re := by
        rw [USeq_succ, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        change _ = _ + ‖CSeq hn z m‖ ^ 2 + _
        rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, w, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hsq_ge : (cVal * VSeq hn z (m + 1)) ^ 2 ≤ ‖USeq hn z (m + 1)‖ ^ 2 := by
        rw [VSeq_succ, hadd_sq]
        have h1 := pow_le_pow_left₀ (mul_nonneg hc_pos.le hVm_pos.le) hih 2
        have h2 : cVal ^ 2 * XSeq hn z m ^ 2 ≤ XSeq hn z m ^ 2 := by
          have : cVal ^ 2 ≤ 1 := by unfold cVal; norm_num
          nlinarith [sq_nonneg (XSeq hn z m)]
        have h3 : cVal ^ 2 * VSeq hn z m * XSeq hn z m ≤ cVal * ‖USeq hn z m‖ * XSeq hn z m := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih hc_pos.le) hXm_pos.le
          linarith
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) hsq_ge

theorem h_bounds : cVal ≤ E.h ∧ E.h ≤ 1 ∧ 0 < ‖E.U‖ := by
  have hcV := E.coherence_prefix E.k (by have := E.hk2; omega) le_rfl
  have hU_pos : 0 < ‖E.U‖ := lt_of_lt_of_le (mul_pos cVal_pos E.V_pos) hcV
  have hU_le : ‖E.U‖ ≤ E.V := norm_sum_le (Finset.range E.k) (CSeq hn z)
  exact ⟨(le_div_iff₀ E.V_pos).2 hcV, (div_le_one E.V_pos).2 hU_le, hU_pos⟩

end EscapeData

/-- Gronwall linear-`X` coefficient `coefX = 1/6 - (11/36 - q^2 / 4) / (1 + r^2)`. -/
noncomputable abbrev coefXVal : ℝ :=
  (1 : ℝ) / 6 - ((11 : ℝ) / 36 - qVal ^ 2 / 4) / (1 + rVal ^ 2)

/-- Gronwall excess-moment coefficient `coefSB = 1/6 - coefX = (11/36 - q^2 / 4) / (1 + r^2)`. -/
noncomputable abbrev coefSBVal : ℝ :=
  (1 : ℝ) / 6 - coefXVal

theorem coefXVal_pos : 0 < coefXVal := by unfold coefXVal qVal rVal; norm_num
theorem coefSBVal_pos : 0 < coefSBVal := by unfold coefSBVal coefXVal qVal rVal; norm_num

/-- Backward Gronwall integrating factor `gHat k i = ∏_{m=i}^{k-1} (1 + 2 / (5 m))`. -/
noncomputable def gHat (k : ℕ) : ℕ → ℝ :=
  fun i => ∏ m ∈ Finset.Ico i k, (1 + (2 / 5 : ℝ) / (m : ℝ))

theorem gHat_self (k : ℕ) : gHat k k = 1 := by simp [gHat]

theorem gHat_step {k m : ℕ} (hmk : m < k) :
    gHat k m = (1 + (2 / 5 : ℝ) / (m : ℝ)) * gHat k (m + 1) := by
  unfold gHat
  have hIco : Finset.Ico m k = insert m (Finset.Ico (m + 1) k) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.prod_insert (by simp)]

theorem gHat_ge_one {k i : ℕ} (hi1 : 1 ≤ i) : 1 ≤ gHat k i := by
  by_cases hik : i ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
    induction d generalizing i with
    | zero => simp [gHat_self]
    | succ p ih =>
      rw [gHat_step (by omega : i < i + (p + 1))]
      have h1 := ih (i := i + 1) (by omega) (Nat.le_add_right _ _)
      rw [show i + 1 + p = i + (p + 1) by omega] at h1
      have hpos : (0 : ℝ) ≤ (2 / 5 : ℝ) / (i : ℝ) := by positivity
      nlinarith
  · unfold gHat
    rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]

theorem gHat_antitone {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    gHat k j ≤ gHat k i := by
  induction j with
  | zero => omega
  | succ p ih =>
    by_cases hip : i ≤ p
    · have h1 := ih hip (by omega)
      have hstep := gHat_step (k := k) (m := p) (by omega)
      have hpos : 0 ≤ ((2 / 5 : ℝ) / (p : ℝ)) * gHat k (p + 1) :=
        mul_nonneg (by positivity) (le_trans zero_le_one (gHat_ge_one (by omega)))
      linarith
    · rw [show i = p + 1 by omega]

theorem sum_gHat_div_eq {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∑ m ∈ Finset.Ico i k, gHat k (m + 1) / (m : ℝ) = (5 / 2 : ℝ) * (gHat k i - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  induction d generalizing i with
  | zero => simp [gHat_self]
  | succ p ih =>
    have hIco : Finset.Ico i (i + (p + 1)) = insert i (Finset.Ico (i + 1) (i + 1 + p)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h1 := ih (i := i + 1) (by omega) (Nat.le_add_right _ _)
    have hkeq : i + 1 + p = i + (p + 1) := by omega
    rw [hIco, Finset.sum_insert (by simp)]
    conv_lhs => rhs; rw [← hkeq]
    rw [h1, hkeq]
    have hstep := gHat_step (k := i + (p + 1)) (m := i) (by omega)
    have hiR : (i : ℝ) ≠ 0 := (by exact_mod_cast (by omega : 0 < i) : (0 : ℝ) < (i : ℝ)).ne'
    rw [hstep]
    field_simp [hiR]; ring

theorem gHat_mul_sub_le {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (5 / 2 : ℝ) * (i : ℝ) * (gHat k i - 1) ≤ (k : ℝ) - (i : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  induction d generalizing i with
  | zero => simp [gHat_self]
  | succ p ih =>
    have h1 := ih (i := i + 1) (by omega) (Nat.le_add_right _ _)
    rw [show i + 1 + p = i + (p + 1) by omega] at h1
    have hstep := gHat_step (k := i + (p + 1)) (m := i) (by omega)
    have hiR_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    have hgh_ge1 : 1 ≤ gHat (i + (p + 1)) (i + 1) := gHat_ge_one (by omega)
    have hrew : (5 / 2 : ℝ) * (i : ℝ) * (gHat (i + (p + 1)) i - 1) =
        1 + ((5 * (i : ℝ) + 2) / (5 * ((i : ℝ) + 1))) *
          ((5 / 2 : ℝ) * (((i + 1 : ℕ) : ℝ)) * (gHat (i + (p + 1)) (i + 1) - 1)) := by
      rw [hstep]; push_cast
      field_simp [hiR_pos.ne', (by linarith : (i : ℝ) + 1 ≠ 0)]; ring
    have hfrac_le1 : (5 * (i : ℝ) + 2) / (5 * ((i : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hterm_nn : 0 ≤ (5 / 2 : ℝ) * (((i + 1 : ℕ) : ℝ)) * (gHat (i + (p + 1)) (i + 1) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hgh_ge1)
    rw [hrew]
    have hm := mul_le_mul hfrac_le1 h1 hterm_nn zero_le_one
    push_cast at hm ⊢
    linarith

theorem sum_gHat_succ_eq_and_le {k : ℕ} (hk1 : 1 ≤ k) :
    (5 / 2 : ℝ) * (∑ i ∈ Finset.Ico 1 k, (gHat k i - 1)) =
      ∑ m ∈ Finset.Ico 1 k, gHat k (m + 1) ∧
    ∑ m ∈ Finset.Ico 1 k, gHat k (m + 1) ≤ (5 / 3 : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  have hpt : ∀ m ∈ Finset.Ico 1 k,
      (3 / 5 : ℝ) * gHat k (m + 1) + (gHat k m - gHat k (m + 1)) =
        (m : ℝ) * gHat k (m + 1) - (((m - 1 : ℕ) : ℝ)) * gHat k m := by
    intro m hm
    obtain ⟨hm1, hmk⟩ := Finset.mem_Ico.1 hm
    have hmR : (m : ℝ) ≠ 0 := (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < (m : ℝ)).ne'
    rw [gHat_step hmk, Nat.cast_sub hm1, Nat.cast_one]
    field_simp [hmR]; ring
  have htel1 : ∀ (K : ℕ), 1 ≤ K →
      ∑ m ∈ Finset.Ico 1 K, (gHat k m - gHat k (m + 1)) = gHat k 1 - gHat k K := by
    intro K hK; induction K with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp
      | succ q =>
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih (by omega)]; ring
  have htel2 : ∀ (K : ℕ), 1 ≤ K →
      ∑ m ∈ Finset.Ico 1 K, ((m : ℝ) * gHat k (m + 1) - (((m - 1 : ℕ) : ℝ)) * gHat k m) =
        (((K - 1 : ℕ) : ℝ)) * gHat k K := by
    intro K hK; induction K with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp
      | succ q =>
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih (by omega)]
        simp only [Nat.add_sub_cancel]; ring
  have hsum_pt := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel1 k hk1, htel2 k hk1, gHat_self, mul_one] at hsum_pt
  have hshift : ∑ i ∈ Finset.Ico 1 k, (gHat k i - 1) =
      (∑ m ∈ Finset.Ico 1 k, gHat k (m + 1)) + (gHat k 1 - 1) - ((k - 1 : ℕ) : ℝ) := by
    have h1 : ∑ i ∈ Finset.Ico 1 k, (gHat k i - 1) =
        (∑ m ∈ Finset.Ico 1 k, ((gHat k m - gHat k (m + 1)) + gHat k (m + 1))) -
          ∑ _i ∈ Finset.Ico 1 k, (1 : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, Finset.sum_add_distrib, htel1 k hk1, gHat_self, Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul, mul_one]
    ring
  refine ⟨by rw [hshift]; linarith, ?_⟩
  have hgh1 : 0 ≤ gHat k 1 - 1 := sub_nonneg.2 (gHat_ge_one le_rfl)
  linarith

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

/-- **Exact Finite-`k` Chebyshev–Telescoping Discrete Gronwall Bound** on `1 - h = 1 - ‖U_k‖ / V_k`. -/
theorem one_sub_h_le_gronwall :
    let Veff := (5 / 3 : ℝ) * E.v
    1 - E.h ≤ (5 / 3 : ℝ) * coefXVal +
      (coefSBVal / E.v) * (E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff))) := by
  intro Veff
  let D : ℕ → ℝ := fun m => VSeq hn z m - ‖USeq hn z m‖
  have hD1 : D 1 = 0 := by
    dsimp [D]; unfold VSeq USeq
    rw [Finset.sum_range_one, Finset.sum_range_one, XSeq_zero, CSeq_zero, norm_one, sub_self]
  -- Step 1: One-step discrete Gronwall inequality via exact SOS discriminant
  have hstep : ∀ m ∈ Finset.Ico 1 E.k,
      D (m + 1) - (1 + (2 / 5 : ℝ) / (m : ℝ)) * D m ≤
        (1 / 6 : ℝ) * XSeq hn z m - ((11 / 36 : ℝ) - qVal ^ 2 / 4) * (VSeq hn z m / (m : ℝ)) := by
    intro m hm
    obtain ⟨hm1, hmk⟩ := Finset.mem_Ico.1 hm
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hmR_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    set Vm := VSeq hn z m
    set um := ‖USeq hn z m‖
    set up := ‖USeq hn z (m + 1)‖
    set xm := XSeq hn z m
    set dm := Vm - um
    have hVm_pos : 0 < Vm := by
      dsimp [Vm]; unfold VSeq
      have hge := Finset.single_le_sum (fun i _ => XSeq_nonneg hn z i)
        (Finset.mem_range.2 (by omega : 0 < m))
      rw [XSeq_zero] at hge; linarith
    have hdm_nn : 0 ≤ dm := sub_nonneg.2 (norm_sum_le (Finset.range m) (CSeq hn z))
    have hdm_ub : dm ≤ (7 / 200 : ℝ) * Vm := by
      have hcoh := E.coherence_prefix m hm1 hmk.le
      dsimp [dm, Vm, um]; unfold cVal at hcoh; linarith
    have hN2 : ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ≤ qVal * Vm := by
      rw [biro_newton_second hn z E.hz0 m hm1]
      calc ‖∑ i ∈ Finset.range m, CSeq hn z i * powerSum z (m - i)‖
          ≤ ∑ i ∈ Finset.range m, ‖CSeq hn z i * powerSum z (m - i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range m, XSeq hn z i * qVal := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [norm_mul]
            have him := Finset.mem_range.1 hi
            exact mul_le_mul_of_nonneg_left
              (E.hS (m - i) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩))
              (norm_nonneg _)
        _ = qVal * Vm := by rw [← Finset.sum_mul, mul_comm]; rfl
    have hup2_ge : um ^ 2 * (1 + 2 / (m : ℝ)) + xm ^ 2 * (1 + (m : ℝ) / 2) -
        qVal ^ 2 * Vm ^ 2 / (2 * (m : ℝ)) ≤ up ^ 2 := by
      have hN2sq := pow_le_pow_left₀ (norm_nonneg _) hN2 2
      set w := USeq hn z m * star (CSeq hn z m)
      have hsq2 : ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 =
          4 * um ^ 2 + (m : ℝ) ^ 2 * xm ^ 2 - 4 * (m : ℝ) * w.re := by
        dsimp [um, xm]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        change _ = 4 * _ + (m : ℝ) ^ 2 * ‖CSeq hn z m‖ ^ 2 - _
        rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, w, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
          Complex.natCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hadd_sq : up ^ 2 = um ^ 2 + xm ^ 2 + 2 * w.re := by
        dsimp [up, um, xm]
        rw [USeq_succ, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        change _ = _ + ‖CSeq hn z m‖ ^ 2 + _
        rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, w, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have h4mw : 4 * um ^ 2 + (m : ℝ) ^ 2 * xm ^ 2 - (qVal * Vm) ^ 2 ≤ 4 * (m : ℝ) * w.re := by
        linarith
      have h2w : (4 * um ^ 2 + (m : ℝ) ^ 2 * xm ^ 2 - (qVal * Vm) ^ 2) / (2 * (m : ℝ)) ≤ 2 * w.re := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hexp : um ^ 2 + xm ^ 2 +
          (4 * um ^ 2 + (m : ℝ) ^ 2 * xm ^ 2 - (qVal * Vm) ^ 2) / (2 * (m : ℝ)) =
          um ^ 2 * (1 + 2 / (m : ℝ)) + xm ^ 2 * (1 + (m : ℝ) / 2) -
            qVal ^ 2 * Vm ^ 2 / (2 * (m : ℝ)) := by
        field_simp [hmR_pos.ne']; ring
      linarith
    set L := um + (5 / 6 : ℝ) * xm - (2 / 5 : ℝ) * dm / (m : ℝ) +
      ((11 / 36 : ℝ) - qVal ^ 2 / 4) * (Vm / (m : ℝ))
    have hL_le_up : L ≤ up := by
      by_cases hL : L ≤ 0
      · exact hL.trans (norm_nonneg _)
      · push Not at hL
        set Am := (m : ℝ) * (18 * (m : ℝ) + 11) / 18
        have hAm_pos : 0 < Am := by dsimp [Am]; positivity
        set Bm := (45 * qVal ^ 2 * Vm + 17 * Vm - 180 * (m : ℝ) * um - 72 * um) / 54
        set Rlb := um ^ 2 * (1 + 2 / (m : ℝ)) + xm ^ 2 * (1 + (m : ℝ) / 2) -
          qVal ^ 2 * Vm ^ 2 / (2 * (m : ℝ))
        have hsos : 4 * Am * (2 * (m : ℝ) * (Rlb - L ^ 2)) =
            (2 * Am * xm + Bm) ^ 2 +
              ((m : ℝ) ^ 2 * dm * ((44191 / 90000 : ℝ) * Vm - (68 / 45 : ℝ) * dm) +
                ((m : ℝ) - 1) * ((245999027519 / 259200000000 : ℝ) * Vm ^ 2 +
                  dm * ((284573 / 112500 : ℝ) * Vm - (968 / 225 : ℝ) * dm)) +
                (3525082557 / 259200000000 : ℝ) * Vm ^ 2 +
                dm * ((632764 / 112500 : ℝ) * Vm - (1544 / 225 : ℝ) * dm)) := by
          have hum_eq : um = Vm - dm := by dsimp [dm]; ring
          dsimp [Rlb, L, Am, Bm]
          rw [hum_eq]; unfold qVal
          field_simp [hmR_pos.ne']; ring
        have hterm1 : 0 ≤ (m : ℝ) ^ 2 * dm * ((44191 / 90000 : ℝ) * Vm - (68 / 45 : ℝ) * dm) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hdm_nn) (by linarith)
        have hterm2 : 0 ≤ ((m : ℝ) - 1) * ((245999027519 / 259200000000 : ℝ) * Vm ^ 2 +
            dm * ((284573 / 112500 : ℝ) * Vm - (968 / 225 : ℝ) * dm)) :=
          mul_nonneg (sub_nonneg.2 hmR_ge1) (add_nonneg (by positivity)
            (mul_nonneg hdm_nn (by linarith)))
        have hterm3 : 0 ≤ (3525082557 / 259200000000 : ℝ) * Vm ^ 2 +
            dm * ((632764 / 112500 : ℝ) * Vm - (1544 / 225 : ℝ) * dm) :=
          add_nonneg (by positivity) (mul_nonneg hdm_nn (by linarith))
        have hprod_nn : 0 ≤ 4 * Am * (2 * (m : ℝ) * (Rlb - L ^ 2)) := by
          rw [hsos]; linarith [sq_nonneg (2 * Am * xm + Bm)]
        have h8m : 0 < 8 * Am * (m : ℝ) := by positivity
        have hR_ge : L ^ 2 ≤ Rlb := by
          by_contra hlt; push Not at hlt
          have hneg : 4 * Am * (2 * (m : ℝ) * (Rlb - L ^ 2)) < 0 := by
            have : 4 * Am * (2 * (m : ℝ) * (Rlb - L ^ 2)) = (8 * Am * (m : ℝ)) * (Rlb - L ^ 2) := by ring
            rw [this]; exact mul_neg_of_pos_of_neg h8m (sub_neg.2 hlt)
          linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (norm_nonneg _) (hR_ge.trans hup2_ge)
    change (VSeq hn z (m + 1) - up) - (1 + (2 / 5 : ℝ) / (m : ℝ)) * dm ≤ _
    rw [VSeq_succ]
    change (Vm + xm - up) - (1 + (2 / 5 : ℝ) / (m : ℝ)) * dm ≤ _
    have hl_rew : (Vm + xm - L) - (1 + (2 / 5 : ℝ) / (m : ℝ)) * dm =
        (1 / 6 : ℝ) * xm - ((11 / 36 : ℝ) - qVal ^ 2 / 4) * (Vm / (m : ℝ)) := by
      dsimp [L, dm]; field_simp [hmR_pos.ne']; ring
    linarith
  -- Step 2: Exact telescoping identity m * X_m - (1 + r^2) * V_m
  have hXm_id : ∀ (m : ℕ), 1 ≤ m →
      (m : ℝ) * XSeq hn z m = (1 + rVal ^ 2) * VSeq hn z m +
        (∑ i ∈ Finset.Ico 1 (m + 1), (i : ℝ) * (deltaSeq hn z i - deltaSeq hn z (i - 1))) +
        rVal * (∑ i ∈ Finset.Ico 1 (m + 1), ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1))) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero =>
        have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
        rw [hIco, Finset.sum_singleton, Finset.sum_singleton]
        unfold VSeq deltaSeq
        rw [Finset.sum_range_one, ASeq_succ, Nat.sub_self, XSeq_zero, ASeq_zero]
        push_cast; ring
      | succ q =>
        have h1 := ih (by omega)
        have hIco : Finset.Ico 1 (q + 2 + 1) = insert (q + 2) (Finset.Ico 1 (q + 1 + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [show q + 1 + 1 = q + 2 from rfl] at h1 ⊢
        rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp), VSeq_succ]
        have hdel1 : deltaSeq hn z (q + 2) = XSeq hn z (q + 2) - rVal * ASeq hn z (q + 2) := rfl
        have hdel0 : deltaSeq hn z (q + 2 - 1) = XSeq hn z (q + 1) - rVal * ASeq hn z (q + 1) := rfl
        have hAs : ASeq hn z (q + 2) = ASeq hn z (q + 1) + aSeq hn z (q + 2) := ASeq_succ hn z (q + 1)
        rw [hdel1, hdel0, hAs]
        push_cast at h1 ⊢
        linear_combination h1
  -- Step 3: Multiply Gronwall step by gHat (E.k) (m + 1) and telescope to D E.k
  have hpt_gron : ∀ m ∈ Finset.Ico 1 E.k,
      gHat E.k (m + 1) * D (m + 1) - gHat E.k m * D m ≤
        coefXVal * (gHat E.k (m + 1) * XSeq hn z m) +
        coefSBVal * ((gHat E.k (m + 1) / (m : ℝ)) *
          ((∑ i ∈ Finset.Ico 1 (m + 1), (i : ℝ) * (deltaSeq hn z i - deltaSeq hn z (i - 1))) +
            rVal * (∑ i ∈ Finset.Ico 1 (m + 1), ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1))))) := by
    intro m hm
    obtain ⟨hm1, hmk⟩ := Finset.mem_Ico.1 hm
    have hgh_nn : 0 ≤ gHat E.k (m + 1) := le_trans zero_le_one (gHat_ge_one (by omega))
    have hmR_ne : (m : ℝ) ≠ 0 := (by exact_mod_cast hm1 : (0 : ℝ) < (m : ℝ)).ne'
    have h1r2 : (1 + rVal ^ 2) ≠ 0 := by positivity
    have hlhs : gHat E.k (m + 1) * D (m + 1) - gHat E.k m * D m =
        gHat E.k (m + 1) * (D (m + 1) - (1 + (2 / 5 : ℝ) / (m : ℝ)) * D m) := by
      rw [gHat_step hmk]; ring
    have hrhs_id : (1 / 6 : ℝ) * XSeq hn z m - ((11 / 36 : ℝ) - qVal ^ 2 / 4) * (VSeq hn z m / (m : ℝ)) =
        coefXVal * XSeq hn z m + (coefSBVal / (m : ℝ)) *
          ((m : ℝ) * XSeq hn z m - (1 + rVal ^ 2) * VSeq hn z m) := by
      unfold coefSBVal coefXVal
      field_simp [hmR_ne, h1r2]; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_left (hstep m hm) hgh_nn).trans ?_
    rw [hrhs_id, hXm_id m hm1]
    exact le_of_eq (by ring)
  have htelD : ∀ (K : ℕ), 1 ≤ K →
      ∑ m ∈ Finset.Ico 1 K, (gHat E.k (m + 1) * D (m + 1) - gHat E.k m * D m) =
        gHat E.k K * D K - gHat E.k 1 * D 1 := by
    intro K hK; induction K with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp
      | succ q =>
        have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih (by omega)]; ring
  have hsum_gron := Finset.sum_le_sum hpt_gron
  have hk1 : 1 ≤ E.k := by have := E.hk2; omega
  rw [htelD E.k hk1, gHat_self, one_mul, hD1, mul_zero, sub_zero,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_gron
  -- Step 4: Double-sum swap lemma by induction on K
  have hswap : ∀ (α β : ℕ → ℝ) (K : ℕ), 1 ≤ K →
      ∑ m ∈ Finset.Ico 1 K, α m * (∑ i ∈ Finset.Ico 1 (m + 1), β i) =
        ∑ i ∈ Finset.Ico 1 K, β i * (∑ m ∈ Finset.Ico i K, α m) := by
    intro α β K hK; induction K with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp
      | succ q =>
        have hIco1 : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco1, Finset.sum_insert (by simp), ih (by omega), Finset.sum_insert (by simp)]
        have hself : Finset.Ico (q + 1) (q + 2) = ({q + 1} : Finset ℕ) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hself, Finset.sum_singleton]
        have hsplit_i : ∑ i ∈ Finset.Ico 1 (q + 1), β i * (∑ m ∈ Finset.Ico i (q + 2), α m) =
            (∑ i ∈ Finset.Ico 1 (q + 1), β i * α (q + 1)) +
              (∑ i ∈ Finset.Ico 1 (q + 1), β i * (∑ m ∈ Finset.Ico i (q + 1), α m)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt := (Finset.mem_Ico.1 hi).2
          have hIco_i : Finset.Ico i (q + 2) = insert (q + 1) (Finset.Ico i (q + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco_i, Finset.sum_insert (by simp)]; ring
        rw [hsplit_i, hIco1, Finset.sum_insert (by simp), ← Finset.sum_mul]; ring
  -- Step 5: Bound the three summed components using Chebyshev and even-split Cauchy–Schwarz
  obtain ⟨hw_sum_eq, hgh_sum_le⟩ := sum_gHat_succ_eq_and_le hk1
  have hk1_pos : (0 : ℝ) < ((E.k - 1 : ℕ) : ℝ) := by exact_mod_cast (by have := E.hk2; omega : 0 < E.k - 1)
  -- Component A: ∑_{1 ≤ m < k} gHat(m+1) X_m ≤ (5/3) V_k
  have hX_mono_on : ∀ i j, 1 ≤ i → i ≤ j → j < E.k → XSeq hn z i ≤ XSeq hn z j := by
    intro i j hi1 hij hjk; induction j with
    | zero => omega
    | succ p ih =>
      by_cases hip : i ≤ p
      · exact (ih hip (by omega)).trans (by simpa using E.hXmono (p + 1) (by omega) hjk)
      · rw [show i = p + 1 by omega]
  have hcompA : ∑ m ∈ Finset.Ico 1 E.k, gHat E.k (m + 1) * XSeq hn z m ≤ (5 / 3 : ℝ) * E.V := by
    have hcheb := chebyshev_sum_Ico (k := E.k) (fun m => XSeq hn z m) (fun m => gHat E.k (m + 1))
      hX_mono_on (fun i j _ hij hjk => gHat_antitone (by omega) (by omega) (by omega))
    have hcomm : ∑ m ∈ Finset.Ico 1 E.k, XSeq hn z m * gHat E.k (m + 1) =
        ∑ m ∈ Finset.Ico 1 E.k, gHat E.k (m + 1) * XSeq hn z m :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm] at hcheb
    have hX_sub_V : ∑ m ∈ Finset.Ico 1 E.k, XSeq hn z m ≤ E.V := by
      unfold V VSeq
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => Finset.mem_range.2 (Finset.mem_Ico.1 hx).2)
        (fun i _ _ => XSeq_nonneg hn z i)
    have hsumX_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 E.k, XSeq hn z m :=
      Finset.sum_nonneg fun i _ => XSeq_nonneg hn z i
    have hprod := hcheb.trans (mul_le_mul hX_sub_V hgh_sum_le
      (Finset.sum_nonneg fun m _ => le_trans zero_le_one (gHat_ge_one (by omega))) E.V_pos.le)
    exact le_of_mul_le_mul_left (by linarith) hk1_pos
  -- Component B: defect double sum ≤ k * A * dVeff
  have hinner_split : ∑ m ∈ Finset.Ico 1 E.k, (gHat E.k (m + 1) / (m : ℝ)) *
      ((∑ i ∈ Finset.Ico 1 (m + 1), (i : ℝ) * (deltaSeq hn z i - deltaSeq hn z (i - 1))) +
        rVal * (∑ i ∈ Finset.Ico 1 (m + 1), ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)))) =
      (∑ i ∈ Finset.Ico 1 E.k, ((i : ℝ) * (deltaSeq hn z i - deltaSeq hn z (i - 1))) *
        (∑ m ∈ Finset.Ico i E.k, gHat E.k (m + 1) / (m : ℝ))) +
      rVal * (∑ i ∈ Finset.Ico 1 E.k, ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) *
        (∑ m ∈ Finset.Ico i E.k, gHat E.k (m + 1) / (m : ℝ))) := by
    have h1 : ∀ m ∈ Finset.Ico 1 E.k, (gHat E.k (m + 1) / (m : ℝ)) *
        ((∑ i ∈ Finset.Ico 1 (m + 1), (i : ℝ) * (deltaSeq hn z i - deltaSeq hn z (i - 1))) +
          rVal * (∑ i ∈ Finset.Ico 1 (m + 1), ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)))) =
        (gHat E.k (m + 1) / (m : ℝ)) *
          (∑ i ∈ Finset.Ico 1 (m + 1), (i : ℝ) * (deltaSeq hn z i - deltaSeq hn z (i - 1))) +
        rVal * ((gHat E.k (m + 1) / (m : ℝ)) *
          (∑ i ∈ Finset.Ico 1 (m + 1), ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)))) :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
        hswap _ _ E.k hk1, hswap _ _ E.k hk1]
  have hcompB : ∑ i ∈ Finset.Ico 1 E.k, ((i : ℝ) * (deltaSeq hn z i - deltaSeq hn z (i - 1))) *
      (∑ m ∈ Finset.Ico i E.k, gHat E.k (m + 1) / (m : ℝ)) ≤ (E.k : ℝ) * E.A * E.dVeff := by
    have hle_tel : ∑ i ∈ Finset.Ico 1 E.k, ((i : ℝ) * (deltaSeq hn z i - deltaSeq hn z (i - 1))) *
        (∑ m ∈ Finset.Ico i E.k, gHat E.k (m + 1) / (m : ℝ)) ≤
        ∑ i ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (i : ℝ)) * (deltaSeq hn z i - deltaSeq hn z (i - 1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hik⟩ := Finset.mem_Ico.1 hi
      rw [sum_gHat_div_eq hi1 hik.le]
      have hdiff_nn : 0 ≤ deltaSeq hn z i - deltaSeq hn z (i - 1) :=
        (E.heta_nn i hi1 hik).trans (E.heta_le_diff i hi1 hik)
      have hiw := gHat_mul_sub_le hi1 hik.le
      nlinarith
    have htel_del : ∀ (K : ℕ), 1 ≤ K →
        ∑ i ∈ Finset.Ico 1 K, ((K : ℝ) - (i : ℝ)) * (deltaSeq hn z i - deltaSeq hn z (i - 1)) =
          (∑ j ∈ Finset.range K, deltaSeq hn z j) - (K : ℝ) * deltaSeq hn z 0 := by
      intro K hK; induction K with
      | zero => omega
      | succ p ih =>
        cases p with
        | zero => simp
        | succ q =>
          have h1 := ih (by omega)
          have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [show q + 1 + 1 = q + 2 from rfl, hIco, Finset.sum_insert (by simp),
              show q + 2 = (q + 1) + 1 from rfl, Finset.sum_range_succ _ (q + 1)]
          have htel0 : ∀ (M : ℕ), 1 ≤ M →
              ∑ x ∈ Finset.Ico 1 M, (deltaSeq hn z x - deltaSeq hn z (x - 1)) =
                deltaSeq hn z (M - 1) - deltaSeq hn z 0 := by
            intro M hM; induction M with
            | zero => omega
            | succ r ihr =>
              cases r with
              | zero => simp
              | succ s =>
                have hIc : Finset.Ico 1 (s + 2) = insert (s + 1) (Finset.Ico 1 (s + 1)) := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hIc, Finset.sum_insert (by simp), ihr (by omega)]
                simp only [Nat.add_sub_cancel]; ring
          have hsh : ∑ x ∈ Finset.Ico 1 (q + 1), (((q + 1 + 1 : ℕ) : ℝ) - (x : ℝ)) *
              (deltaSeq hn z x - deltaSeq hn z (x - 1)) =
              (∑ x ∈ Finset.Ico 1 (q + 1), (((q + 1 : ℕ) : ℝ) - (x : ℝ)) *
                (deltaSeq hn z x - deltaSeq hn z (x - 1))) +
              (∑ x ∈ Finset.Ico 1 (q + 1), (deltaSeq hn z x - deltaSeq hn z (x - 1))) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
          rw [hsh, h1, htel0 (q + 1) (by omega)]; simp only [Nat.add_sub_cancel]; push_cast; ring
    refine hle_tel.trans_eq ?_
    rw [htel_del E.k hk1]
    have hd0 : deltaSeq hn z 0 = 1 - rVal := by unfold deltaSeq; rw [XSeq_zero, ASeq_zero, mul_one]
    have hsum_d : ∑ j ∈ Finset.range E.k, deltaSeq hn z j = (E.k : ℝ) * E.A * E.dV := by
      rw [← E.V_sub_rW_eq]; unfold dV; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    rw [hd0, hsum_d]; unfold dVeff; have hA_ne := E.A_pos.ne'; field_simp [hA_ne]
  -- Component C: radial weighted sum via even-split Cauchy–Schwarz
  let wG : ℕ → ℝ := fun i => (5 / 2 : ℝ) * (gHat E.k i - 1)
  have hwG_pos : ∀ i ∈ Finset.Ico 1 E.k, 0 < wG i := by
    intro i hi
    obtain ⟨hi1, hik⟩ := Finset.mem_Ico.1 hi
    dsimp [wG]
    have hstep := gHat_step hik
    have hge1 := gHat_ge_one (k := E.k) (i := i + 1) (by omega)
    have h25 : (0 : ℝ) < (2 / 5 : ℝ) / (i : ℝ) := by
      have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
      positivity
    nlinarith
  have hwX_le : ∑ i ∈ Finset.Ico 1 E.k, wG i * XSeq hn z (i - 1) ≤ (E.k : ℝ) * E.A * Veff := by
    have hXm1_mono : ∀ i j, 1 ≤ i → i ≤ j → j < E.k → XSeq hn z (i - 1) ≤ XSeq hn z (j - 1) := by
      intro i j hi1 hij hjk; induction j with
      | zero => omega
      | succ p ih =>
        by_cases hip : i ≤ p
        · cases p with
          | zero => omega
          | succ q =>
            exact (ih hip (by omega)).trans (by simpa using E.hXmono (q + 1) (by omega) (by omega))
        · rw [show i = p + 1 by omega]
    have hwG_anti : ∀ i j, 1 ≤ i → i ≤ j → j < E.k → wG j ≤ wG i := by
      intro i j hi1 hij hjk; dsimp [wG]
      linarith [gHat_antitone (k := E.k) hi1 hij hjk.le]
    have hcheb := chebyshev_sum_Ico (k := E.k) (fun i => XSeq hn z (i - 1)) wG hXm1_mono hwG_anti
    have hcomm : ∑ i ∈ Finset.Ico 1 E.k, XSeq hn z (i - 1) * wG i =
        ∑ i ∈ Finset.Ico 1 E.k, wG i * XSeq hn z (i - 1) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm] at hcheb
    have hVm_le : ∑ i ∈ Finset.Ico 1 E.k, XSeq hn z (i - 1) ≤ (E.k : ℝ) * E.A * E.v := by
      change E.Vm ≤ _
      have : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
      rw [this]; exact mul_le_mul_of_nonneg_left E.vm_le_v E.kA_pos.le
    have hwG_sum : ∑ j ∈ Finset.Ico 1 E.k, wG j ≤ (5 / 3 : ℝ) * ((E.k - 1 : ℕ) : ℝ) := by
      dsimp [wG]; rw [← Finset.mul_sum, hw_sum_eq]; exact hgh_sum_le
    have hprod := hcheb.trans (mul_le_mul hVm_le hwG_sum
      (Finset.sum_nonneg fun j hj => (hwG_pos j hj).le) (by positivity [E.kA_pos, E.v_pos]))
    dsimp [Veff]
    exact le_of_mul_le_mul_left (by linarith) hk1_pos
  have hcompC : ∑ i ∈ Finset.Ico 1 E.k, ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) *
      (∑ m ∈ Finset.Ico i E.k, gHat E.k (m + 1) / (m : ℝ)) ≤
      (E.k : ℝ) * E.A * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff)) := by
    have hrew : ∑ i ∈ Finset.Ico 1 E.k, ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) *
        (∑ m ∈ Finset.Ico i E.k, gHat E.k (m + 1) / (m : ℝ)) =
        ∑ i ∈ Finset.Ico 1 E.k, wG i * ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [sum_gHat_div_eq (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2.le]; dsimp [wG]; ring
    rw [hrew]
    have hcs := weighted_cs_div_sq (Finset.Ico 1 E.k)
      (fun i => wG i * XSeq hn z (i - 1))
      (fun i => wG i * ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)))
      (fun i hi => mul_pos (hwG_pos i hi) (E.hXpos (i - 1) (by have := (Finset.mem_Ico.1 hi).2; omega)))
    have hrhs_cs : ∑ i ∈ Finset.Ico 1 E.k,
        (wG i * ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1))) ^ 2 / (wG i * XSeq hn z (i - 1)) =
        ∑ i ∈ Finset.Ico 1 E.k, wG i *
          (((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) ^ 2 / XSeq hn z (i - 1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hw_ne := (hwG_pos i hi).ne'
      field_simp [hw_ne]
    rw [hrhs_cs] at hcs
    have hfac2 : ∑ i ∈ Finset.Ico 1 E.k, wG i *
        (((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) ^ 2 / XSeq hn z (i - 1)) ≤
        (E.k : ℝ) * E.A * (2 * xiVal * Veff + 2 * E.dVeff) := by
      calc ∑ i ∈ Finset.Ico 1 E.k, wG i *
            (((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) ^ 2 / XSeq hn z (i - 1))
          ≤ ∑ i ∈ Finset.Ico 1 E.k, wG i * (2 * xiVal * XSeq hn z (i - 1) + 2 * (i : ℝ) * etaSeq hn z i) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hwG_pos i hi).le
            obtain ⟨hi1, hik⟩ := Finset.mem_Ico.1 hi
            have hr1 := E.hR1 i hi1 hik
            have hdel_nn : 0 ≤ kapVal * deltaSeq hn z (i - 1) :=
              mul_nonneg kapVal_pos.le (by linarith [(E.hdel (i - 1) (by omega)).1, rVal_lt_one])
            exact hr1.trans (by linarith [hdel_nn])
        _ = 2 * xiVal * (∑ i ∈ Finset.Ico 1 E.k, wG i * XSeq hn z (i - 1)) +
              2 * (∑ i ∈ Finset.Ico 1 E.k, (wG i * (i : ℝ)) * etaSeq hn z i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * xiVal * ((E.k : ℝ) * E.A * Veff) +
              2 * (∑ i ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - (i : ℝ)) * etaSeq hn z i) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hwX_le (by positivity [xiVal_pos]))
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by norm_num))
            obtain ⟨hi1, hik⟩ := Finset.mem_Ico.1 hi
            have hiw : wG i * (i : ℝ) ≤ (E.k : ℝ) - (i : ℝ) := by
              dsimp [wG]; linarith [gHat_mul_sub_le hi1 hik.le]
            exact mul_le_mul_of_nonneg_right hiw (E.heta_nn i hi1 hik)
        _ ≤ (E.k : ℝ) * E.A * (2 * xiVal * Veff + 2 * E.dVeff) := by
            exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left E.eta_weighted_sums_w.2.2 (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)
    have hVeff_pos : 0 < Veff := by dsimp [Veff]; positivity [E.v_pos]
    have harg_nn : 0 ≤ 2 * Veff * (xiVal * Veff + E.dVeff) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg xiVal_pos.le hVeff_pos.le) E.dVeff_bounds.1)
    have hsq_goal : (∑ i ∈ Finset.Ico 1 E.k, wG i * ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1))) ^ 2 ≤
        ((E.k : ℝ) * E.A * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt harg_nn]
      have hfac2_nn : 0 ≤ ∑ i ∈ Finset.Ico 1 E.k, wG i *
          (((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) ^ 2 / XSeq hn z (i - 1)) :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hwG_pos i hi).le
          (div_nonneg (sq_nonneg _) (E.hXpos (i - 1) (by have := (Finset.mem_Ico.1 hi).2; omega)).le)
      calc _ ≤ (∑ i ∈ Finset.Ico 1 E.k, wG i * XSeq hn z (i - 1)) *
              (∑ i ∈ Finset.Ico 1 E.k, wG i *
                (((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) ^ 2 / XSeq hn z (i - 1))) := hcs
        _ ≤ ((E.k : ℝ) * E.A * Veff) * ((E.k : ℝ) * E.A * (2 * xiVal * Veff + 2 * E.dVeff)) :=
            mul_le_mul hwX_le hfac2 hfac2_nn (by positivity [E.kA_pos])
        _ = ((E.k : ℝ) * E.A) ^ 2 * (2 * Veff * (xiVal * Veff + E.dVeff)) := by ring
    by_cases hneg : ∑ i ∈ Finset.Ico 1 E.k, wG i * ((i : ℝ) * aSeq hn z i - rVal * XSeq hn z (i - 1)) ≤ 0
    · exact hneg.trans (mul_nonneg E.kA_pos.le (Real.sqrt_nonneg _))
    · exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
        (mul_nonneg E.kA_pos.le (Real.sqrt_nonneg _)) hsq_goal
  -- Combine Components A, B, C and divide by V_k = k * A * v!
  rw [hinner_split] at hsum_gron
  have hDk_le : D E.k ≤ coefXVal * ((5 / 3 : ℝ) * E.V) +
      coefSBVal * ((E.k : ℝ) * E.A * E.dVeff +
        rVal * ((E.k : ℝ) * E.A * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff)))) := by
    have hA := mul_le_mul_of_nonneg_left hcompA coefXVal_pos.le
    have hBC := mul_le_mul_of_nonneg_left
      (add_le_add hcompB (mul_le_mul_of_nonneg_left hcompC rVal_pos.le)) coefSBVal_pos.le
    exact hsum_gron.trans (add_le_add hA hBC)
  have h1mh : 1 - E.h = D E.k / E.V := by
    have : D E.k = E.V - ‖E.U‖ := rfl
    rw [this]; unfold h
    rw [sub_div, div_self E.V_pos.ne']
  have hV_eq : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  rw [h1mh]
  calc D E.k / E.V
      ≤ (coefXVal * ((5 / 3 : ℝ) * E.V) +
          coefSBVal * ((E.k : ℝ) * E.A * E.dVeff +
            rVal * ((E.k : ℝ) * E.A * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff))))) / E.V :=
        div_le_div_of_nonneg_right hDk_le E.V_pos.le
    _ = (5 / 3 : ℝ) * coefXVal +
          (coefSBVal / E.v) * (E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff))) := by
        rw [hV_eq]
        have hk_ne := E.kR_pos.ne'
        have hA_ne := E.A_pos.ne'
        have hv_ne := E.v_pos.ne'
        field_simp [hk_ne, hA_ne, hv_ne]

end EscapeData

end TruthMines.TuranPowerSum
