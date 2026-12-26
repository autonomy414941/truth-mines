module

public import TruthMines.Results.FourRendezvous.DiscountedFrames

/-!
# An almost invariant span of short tests

At the smaller bonus every coefficient of a bounded vector is controlled
by the weight of the corresponding column. At the larger bonus every
one-letter extension of a chosen test has small coefficients in the
auxiliary directions, inversely proportional to its old weight. The
weights cancel when the two estimates are composed.
-/

@[expose] public section

open Matrix Finset

namespace TruthMines.Results.FourRendezvous.Volume

variable {I α : Type*} [Fintype I] [DecidableEq I] {C : Set (Column I)}
    {s D : ℝ} {M : ℕ} {X : Frame I}

noncomputable def mix (X : Frame I) (c : I → ℝ) (i : I) := ∑ j, c j * (X j).vec i
noncomputable def coeff (X : Frame I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  (mat X).det⁻¹ • (mat X).cramer

lemma coeff_apply (X : Frame I) (v : I → ℝ) (i : I) :
    coeff X v i = (mat X).cramer v i / (mat X).det := by
  simp [coeff, div_eq_inv_mul]

lemma mix_coeff (h : (mat X).det ≠ 0) (v : I → ℝ) (i : I) : mix X (coeff X v) i = v i := by
  have he := congrFun (mulVec_cramer (mat X) v) i
  simp only [mulVec, dotProduct, mat, of_apply, Pi.smul_apply, smul_eq_mul] at he
  simp only [mix, coeff_apply, div_eq_mul_inv, mul_right_comm _ (mat X).det⁻¹, ← sum_mul]
  rw [← div_eq_mul_inv, div_eq_iff h]
  simpa only [mat, of_apply, mul_comm] using he

lemma coeff_mix (h : (mat X).det ≠ 0) (c : I → ℝ) (i : I) :
    coeff X (mix X c) i = c i := by
  rw [coeff_apply, cramer_apply, div_eq_iff h]
  exact (mat X).det_updateCol_sum i c

lemma Best.bound {v : Column I} (h : Best C s X) (hs : 0 < s) (ha : ∀ i, axis i ∈ C)
    (hv : v ∈ C) (i : I) : |coeff X v.vec i| * weight s v ≤ weight s (X i) := by
  rw [coeff_apply, abs_div, div_mul_eq_mul_div, div_le_iff₀ (abs_pos.mpr (h.det_ne ha)), mul_comm (weight s (X i))]
  exact h.change hs hv i

omit [DecidableEq I] in
lemma sum_abs_bound {f : I → ℝ} {b : ℝ} (hf : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ Fintype.card I * b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => hf i)

lemma Best.coeff_bound (h : Best C s X) (hs : 0 < s) (ha : ∀ i, axis i ∈ C)
    {c : I → ℝ} (hc : ∀ i, |mix X c i| ≤ 2) (i : I) :
    |c i| ≤ Fintype.card I * (2 * weight s (X i)) := by
  have he : mix X c = ∑ j, (mix X c j) • (axis j).vec := by
    ext j
    simp [Finset.sum_apply, axis, Pi.single_apply, mul_ite]
  have hid : c i = ∑ j, mix X c j * coeff X (axis j).vec i := by
    calc
      _ = coeff X (mix X c) i := (coeff_mix (h.det_ne ha) c i).symm
      _ = _ := by conv => lhs; rw [he]
                  simp [map_sum, Finset.sum_apply]
  rw [hid]
  apply sum_abs_bound
  intro j
  rw [abs_mul]
  have hax := h.bound hs ha (ha j) i
  simp only [weight,axis,pow_zero,div_one,mul_one] at hax
  exact mul_le_mul (hc j) hax (abs_nonneg _) (by norm_num)

noncomputable def project (X : Frame I) (v : I → ℝ) (j : I) : ℝ :=
  if (X j).tag = 0 then 0 else coeff X v j

def Supported (X : Frame I) (c : I → ℝ) := ∀ j, (X j).tag = 0 → c j = 0

lemma project_supported (X : Frame I) (v : I → ℝ) : Supported X (project X v) :=
  fun j hj => by simp [project,hj]

private lemma proj_err {o : Orbit I α}
    (h : Best (o.columns M) s X) (hs : 0 < s)
    {w : List α} (hw : w.length ≤ M) (i : I) :
    |mix X (project X (o.col w)) i - o.col w i| * weight s (o.entry w) ≤ Fintype.card I := by
  have he : mix X (project X (o.col w)) i - o.col w i =
      ∑ j, (project X (o.col w) j - coeff X (o.col w) j) * (X j).vec i := by
    simp only [sub_mul, sum_sub_distrib]
    exact congrArg (mix X (project X (o.col w)) i - ·)
      (mix_coeff (h.det_ne (o.axis_mem _)) (o.col w) i).symm
  have hw0 := weight_pos hs (o.entry w)
  rw [he, ← abs_of_pos hw0, ← abs_mul, sum_mul]
  simpa only [mul_one] using (sum_abs_bound (b := 1) (f := fun j =>
    (project X (o.col w) j - coeff X (o.col w) j) * (X j).vec i * weight s (o.entry w)) (by
      intro j
      by_cases hj : (X j).tag = 0
      · have hb := h.bound hs (o.axis_mem _) (o.entry_mem hw) j
        have hwt : weight s (X j) ≤ 1 := by
          unfold weight
          rw [hj,pow_zero]
          exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
        rcases o.entries h.1 i j with hi|hi
        · simp [hi]
        · simpa only [hi,project,hj,ite_true,zero_sub,mul_one,abs_mul,abs_neg,abs_of_pos hw0]
            using (show |coeff X (o.col w) j| * weight s (o.entry w) ≤ 1 from hb.trans hwt)
      · simp [project,hj]))

namespace Orbit
variable {o : Orbit I α}

lemma length_lt (h : Best (o.columns M) s X) (hs : 0 < s) (hM : Fintype.card I ≤ M)
    (hsize : (Fintype.card I : ℝ) ^ Fintype.card I < 2 ^ (M - Fintype.card I))
    {i : I} {w : List α} (hi : X i = o.entry w) : w.length < M := by
  by_contra! hle
  have hv := o.volume_one hs hM h
  rw [volume,le_div_iff₀ (by positivity),one_mul] at hv
  have hb : |(mat X).det| ≤ (Fintype.card I : ℝ) ^ Fintype.card I := by
    -- Removing all length penalties leaves the same binary matrix.
    let Y : Frame I := fun j => test (X j).vec 0
    have hy : ∀ a b, (Y b).vec a = 0 ∨ (Y b).vec a = 1 := o.entries (X := X) h.1
    have hd : delay Y = 0 := by simp [delay,Y,test]
    have he : mat Y = mat X := rfl
    simpa [volume,hd,he] using volume_le hy
  have hd : M - Fintype.card I ≤ delay X := by
    have hx : (X i).delay ≤ delay X := single_le_sum (f := fun j => (X j).delay)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [hi] at hx
    exact (Nat.sub_le_sub_right hle _).trans hx
  exact hsize.not_ge ((pow_le_pow_right₀ (by norm_num) hd).trans (hv.trans hb))


/-- One basis at two weights. The ratio `D` will be much larger than
the length of the reset sequence in the final argument. -/
structure Window (o : Orbit I α) (M : ℕ) (s D : ℝ) (X : Frame I) : Prop where
  low : Best (o.columns M) s X
  high : Best (o.columns M) (s * D) X
  hs : 1 ≤ s
  hd : 1 ≤ D
  hm : Fintype.card I ≤ M
  size : (Fintype.card I : ℝ) ^ Fintype.card I < 2 ^ (M - Fintype.card I)

namespace Window
variable (h : Window o M s D X)
include h

lemma extension (a : α) (j i : I) (hj : (X j).tag ≠ 0) :
    let v := (X j).vec ∘ o.step a
    |mix X (project X v) i - v i| * (weight s (X j) * D) ≤ 2 * Fintype.card I := by
  have hs : 0 < s := zero_lt_one.trans_le h.hs
  have hd : 0 < D := zero_lt_one.trans_le h.hd
  rcases h.low.1 j with ⟨k,hk⟩ | ⟨w,_,hw⟩
  · exact (hj (by rw [hk]; rfl)).elim
  have hl := length_lt h.low hs h.hm h.size hw
  have ht := proj_err h.high (mul_pos hs hd) (w := a::w) (by simpa) i
  have hwt : weight s (X j) * D ≤ 2 * weight (s*D) (o.entry (a::w)) := by
    rw [hw]
    simp only [weight,entry,test,pow_one,List.length_cons]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ s*D * (2:ℝ)^(w.length - Fintype.card I + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  dsimp only
  rw [hw]
  change |mix X (project X (o.col w ∘ o.step a)) i - (o.col w ∘ o.step a) i| * _ ≤ _
  rw [← o.cons]
  rw [hw] at hwt
  refine (mul_le_mul_of_nonneg_left hwt (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

lemma start :
    ∃ c : I → ℝ, Supported X c ∧
      ∀ i, |mix X c i - o.col [] i| * D ≤ Fintype.card I := by
  refine ⟨_,project_supported X (o.col []),fun i => ?_⟩
  have hs : 0 < s := zero_lt_one.trans_le h.hs
  have hd : 0 < D := zero_lt_one.trans_le h.hd
  have he := proj_err h.high (mul_pos hs hd) (w := []) (Nat.zero_le _) i
  simp only [weight,entry,test,List.length_nil,Nat.zero_sub,pow_one,pow_zero,div_one] at he
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd.le h.hs) (abs_nonneg _)).trans he

/-- Approximating a pullback costs an additive error independent of the frame. -/
lemma advance (a : α) {c : I → ℝ} (hc : Supported X c)
    (hb : ∀ i, |mix X c i| ≤ 2) :
    ∃ d : I → ℝ, Supported X d ∧
      ∀ i, |mix X d i - mix X c (o.step a i)| * D ≤ 4 * (Fintype.card I : ℝ)^3 := by
  let v (j : I) := (X j).vec ∘ o.step a
  let d (k : I) := ∑ j, c j * project X (v j) k
  have hs : 0 < s := zero_lt_one.trans_le h.hs
  have hd : 0 < D := zero_lt_one.trans_le h.hd
  refine ⟨d,fun k hk => sum_eq_zero fun j _ => by simp [project,hk],fun i => ?_⟩
  have he : mix X d i - mix X c (o.step a i) =
      ∑ j, c j * (mix X (project X (v j)) i - v j i) := by
    simp only [mix,d,mul_sub,sum_sub_distrib,sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
    rfl
  rw [he, ← abs_of_pos hd, ← abs_mul, sum_mul]
  let m : ℝ := Fintype.card I
  have hm : 0 ≤ m := Nat.cast_nonneg _
  rw [show 4*(Fintype.card I : ℝ)^3 = m*(4*m^2) by unfold m; ring]
  apply sum_abs_bound
  intro j
  by_cases hj : (X j).tag = 0
  · rw [hc j hj, zero_mul, zero_mul, abs_zero]; positivity
  rw [abs_mul, abs_mul, abs_of_pos hd]
  have hw := h.low.coeff_bound hs (o.axis_mem _) hb j
  have he' : |mix X (project X (v j)) i - v j i| * (weight s (X j) * D) ≤ 2*m :=
    h.extension a j i hj
  calc
    _ ≤ (m * (2 * weight s (X j))) * |mix X (project X (v j)) i - v j i| * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) hd.le
    _ = 2*m * (|mix X (project X (v j)) i - v j i| * (weight s (X j) * D)) := by ring
    _ ≤ 2*m * (2*m) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = 4*m^2 := by ring

end Window
end Orbit
end TruthMines.Results.FourRendezvous.Volume
