module

public import TruthMines.StrictStability.Stability
public import Mathlib.Data.Fintype.Pi

/-! The joint spectral radius via the maximum induced infinity norm
of products of each length. We show that its strict threshold is exactly
the uniform exponential condition, including when products are bounded
but do not decay. -/

@[expose] public noncomputable section

namespace TruthMines.StrictStability

open Filter Topology

variable {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ)

def ProductBounded : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (w : List S) (i j : U), |(wordProd A w i j:ℝ)| ≤ C

def largestRow (n : ℕ) : ℝ :=
  sSup (Set.range fun x : (Fin n → S) × U =>
    ∑ j : U, |(wordProd A (List.ofFn x.1) x.2 j:ℝ)|)

/-- The Rota–Strang joint spectral radius. The limsup ignores n = 0. -/
def jointSpectralRadius : ℝ :=
  limsup (fun n : ℕ => largestRow A n ^ ((n:ℝ)⁻¹)) atTop

variable [Fintype S] [Nonempty S] [Nonempty U]

omit [Nonempty S] [Nonempty U] in
private theorem row_lower (w : List S) (i : U) :
    ∑ j, |(wordProd A w i j:ℝ)| ≤ largestRow A w.length := by
  apply le_csSup (Set.finite_range _).bddAbove
  exact ⟨(w.get,i),by simp⟩

omit [Nonempty S] [Nonempty U] in
private theorem entry_lower (w : List S) (i j : U) :
    |(wordProd A w i j:ℝ)| ≤ largestRow A w.length :=
  le_trans (Finset.single_le_sum (f := fun j => |(wordProd A w i j:ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) (row_lower A w i)

private theorem row_nonneg (n : ℕ) : 0 ≤ largestRow A n := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨i⟩ := ‹Nonempty U›
  simpa using (abs_nonneg _).trans (entry_lower A (List.replicate n s) i i)

omit [Fintype S] in
private theorem row_upper (n : ℕ) (b : ℝ)
    (h : ∀ (w : List S), w.length = n → ∀ i j, |(wordProd A w i j:ℝ)| ≤ b) :
    largestRow A n ≤ Fintype.card U * b := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨⟨w,i⟩,rfl⟩
  rw [←nsmul_eq_mul,←Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => h _ (List.length_ofFn) i j

private theorem to_root_bound {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (h : largestRow A n ≤ t^n) : largestRow A n ^ ((n:ℝ)⁻¹) ≤ t :=
  (Real.rpow_le_rpow (row_nonneg A n) h (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast ht hn.ne')

private theorem root_bounded :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => largestRow A n ^ ((n:ℝ)⁻¹)) := by
  let L := largestRow A 1
  have hL : 0 ≤ L := row_nonneg A 1
  have he (w : List S) (i j : U) : |(wordProd A w i j:ℝ)| ≤ L^w.length := by
    induction w generalizing i with
    | nil =>
      simp only [wordProd_nil,Matrix.one_apply,List.length_nil,pow_zero]
      split <;> norm_num
    | cons a w ih =>
      rw [wordProd_cons,Matrix.mul_apply,Rat.cast_sum,List.length_cons,pow_succ']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hr : ∑ k, |(A a i k:ℝ)| ≤ L := by
        simpa [L] using row_lower A [a] i
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (pow_nonneg hL w.length))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => by
        rw [Rat.cast_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (ih k) (abs_nonneg _)
  have hc : (1:ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  apply isBoundedUnder_of_eventually_le (a := Fintype.card U * L)
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply to_root_bound A hn (by positivity)
  rw [mul_pow]
  refine (row_upper A n (L^n) (fun w hw i j => by simpa [hw] using he w i j)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc hn.ne') (pow_nonneg hL _)

private theorem radius_upper {C ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ (w : List S) (i j : U), |(wordProd A w i j:ℝ)| ≤ C * ρ^w.length) :
    jointSpectralRadius A ≤ ρ := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have hp := hρ.trans ht
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ ρ/t) ((div_lt_one hp).mpr ht)).const_mul ((Fintype.card U:ℝ)*C)
  rw [mul_zero] at hl
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    (Eventually.of_forall fun n => Real.rpow_nonneg (row_nonneg A n) _)) ?_
  filter_upwards [eventually_gt_atTop 0,hl.eventually (gt_mem_nhds zero_lt_one)] with n hn hb
  apply to_root_bound A hn hp.le
  refine (row_upper A n (C*ρ^n) (fun w hw i j => by simpa [hw] using h w i j)).trans ?_
  rw [div_pow,←mul_div_assoc,div_lt_one (by positivity)] at hb
  simpa only [mul_assoc] using hb.le

theorem bounded_radius (h : ProductBounded A) : jointSpectralRadius A ≤ 1 := by
  obtain ⟨C,_,hb⟩ := h
  apply radius_upper A (C := C) zero_lt_one
  simpa using hb

theorem radius_iff : jointSpectralRadius A < 1 ↔ StrictlyStable A := by
  constructor
  · intro h
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) h)
    obtain ⟨hp,hl⟩ := max_lt_iff.mp ht
    have hu := eventually_lt_of_limsup_lt hl (root_bounded A)
    apply Decays.strict
    intro ε hε
    have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le ht').eventually (gt_mem_nhds hε)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (hu.and hs))
    refine ⟨N,fun w hw i j => ?_⟩
    obtain ⟨hn,hb,hs'⟩ := hN _ hw
    refine (entry_lower A w i j).trans_lt (lt_of_le_of_lt ?_ hs')
    have he := pow_le_pow_left₀ (Real.rpow_nonneg (row_nonneg A w.length) _) hb.le w.length
    rwa [Real.rpow_inv_natCast_pow (row_nonneg A _) hn.ne'] at he
  · rintro ⟨C,ρ,_,hp,hr,h⟩
    exact (radius_upper A hp h).trans_lt hr

end TruthMines.StrictStability
