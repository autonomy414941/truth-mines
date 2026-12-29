module

public import TruthMines.Results.LacunarySeries.Dominant

/-!
# Rigidity of linear relations between normalized powers

The dominant powers produce a relation over the period field, since each
surviving multiplier is a fixed power of the base. Remove those indices and
repeat. This separates even groups whose relative displacements tend to
zero while their absolute displacements tend to infinity.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {ι : Type} {s : Scale} {z : ℂ} {r : ℝ} {e : ι → ℕ → ℕ}
  {a : ι → ℂ} {I : Finset ι}

theorem residual_relation (hz : z ≠ 0)
    (he : ∀ i ∈ I, Tendsto (fun n => (e i n : ℝ) / s.t n) s.along (𝓝 r))
    (ha : ∀ᶠ n in s.along, ∑ i ∈ I, z ^ e i n * a i = 0) :
    ∑ i ∈ I, s.red (residualPower s z r (e i)) * algebraMap ℂ s.Residue (a i) = 0 := by
  let f (i : I) := residualPower s z r (e i) * (fun _ => a i)
  have hs (i : I) : Slow s (f i) :=
    (residualPower_slow hz (he _ i.property)).mul (slow_const _ _)
  have h : (∑ i ∈ I.attach, f i) =ᶠ[s.along] 0 := by
    filter_upwards [ha] with n hn
    simp only [Finset.sum_apply, f, Pi.mul_apply, residualPower, div_mul_eq_mul_div,
      ← Finset.sum_div, Pi.zero_apply]
    rw [Finset.sum_attach I (fun i => z ^ e i n * a i), hn, zero_div]
  have h' := Scale.red_fast (fast_of_eventually_zero h)
  rw [Scale.red_sum I.attach hs] at h'
  rw [← Finset.sum_attach]
  refine (Finset.sum_congr rfl ?_).trans h'
  exact fun i _ => by
    simp only [f, Scale.red_mul (residualPower_slow hz (he _ i.property))
      (slow_const _ _), Scale.red_const]

private theorem offset_class (s : Scale) (e : ι → ℕ → ℕ) {i : ι} (hi : i ∈ I) :
    ∃ (J : Finset ι) (d : ι → ℕ), J ⊆ I ∧ i ∈ J ∧
      (∀ᶠ n in s.along, ∀ j ∈ J, e j n - e i n = d j) ∧
      ∀ j ∈ I, j ∉ J → Tendsto (fun n => e j n - e i n) s.along atTop := by
  let P (j : ι) (k : ℕ) := ∀ᶠ n in s.along, e j n - e i n = k
  let J := I.filter fun j => ∃ k, P j k
  let d (j : ι) := if h : ∃ k, P j k then h.choose else 0
  refine ⟨J,d,Finset.filter_subset _ _,Finset.mem_filter.mpr ⟨hi,0,?_
    ⟩,(eventually_all_finset J).mpr ?_,?_⟩
  · exact .of_forall fun _ => Nat.sub_self _
  · intro j hj
    have hex := (Finset.mem_filter.mp hj).2
    simpa only [d, dite_eq_left hex] using hex.choose_spec
  · intro j hj hn
    exact (s.constant_or_grows _).resolve_left fun h => hn (Finset.mem_filter.mpr ⟨hj,h⟩)

private theorem remove_offsets {i : ι} {J : Finset ι} {d : ι → ℕ}
    (hmin : ∀ᶠ n in s.along, ∀ j ∈ I, e i n ≤ e j n)
    (hsub : J ⊆ I) (hd : ∀ᶠ n in s.along, ∀ j ∈ J, e j n - e i n = d j)
    (h : ∑ j ∈ J, z ^ d j * a j = 0) :
    ∀ᶠ n in s.along, ∑ j ∈ J, z ^ e j n * a j = 0 := by
  filter_upwards [hmin, hd] with n hn hdn
  rw [← mul_zero (z ^ e i n), ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [← mul_assoc, ← pow_add, ← hdn j hj, Nat.add_sub_of_le (hn j (hsub hj))]

/-- Every fixed complex linear relation in the residue field is built
from exact relations in blocks of bounded offsets. In particular, we
can weight the powers by any multiplier that is eventually constant
on each such block. -/
theorem rigidity [Fintype ι] (hz : z ≠ 0) (hz' : ‖z‖ < 1) (hzP : z ∈ PeriodComplex)
    (he : ∀ i ∈ I, Tendsto (fun n => (e i n : ℝ) / s.t n) s.along (𝓝 r))
    (ha : ∑ i ∈ I, s.red (residualPower s z r (e i)) * algebraMap ℂ s.Residue (a i) = 0)
    {c : ι → ℂ}
    (hc : ∀ w : ι → PeriodComplex, ∑ i, (w i : ℂ) * a i = 0 → ∑ i, (w i : ℂ) * c i = 0)
    (M : ℕ → ℕ → ℂ)
    (hs : ∀ i ∈ I, ∀ k, ∀ᶠ n in s.along, M n (e i n + k) = M n (e i n)) :
    ∀ᶠ n in s.along, ∑ j ∈ I, z ^ e j n * c j * M n (e j n) = 0 := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨i,hi,hmin⟩ := s.least_exponent e hn
    obtain ⟨J,d,hsub,hiJ,hd,ht⟩ := offset_class s e hi
    let w (j : ι) : PeriodComplex := if j ∈ J then ⟨z ^ d j, pow_mem hzP _⟩ else 0
    have hw (j : ι) (hj : j ∈ I) :
        Tendsto (fun n => z ^ (e j n - e i n)) s.along (𝓝 (w j : ℂ)) := by
      by_cases hj' : j ∈ J
      · simp only [w, ite_eq_left hj', Subtype.coe_mk]
        exact tendsto_const_nhds.congr' (hd.mono fun n h => by simp only [h j hj'])
      · simp only [w, ite_eq_right hj', ZeroMemClass.coe_zero]
        exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz').comp (ht j hj hj')
    have sum_w (T : Finset ι) (hT : J ⊆ T) (b : ι → ℂ) :
        ∑ j ∈ T, (w j : ℂ) * b j = ∑ j ∈ J, z ^ d j * b j := by
      rw [← Finset.sum_subset hT]
      · exact Finset.sum_congr rfl fun j hj => by simp [w,hj]
      · intro j _ hj
        simp [w,hj]
    have hw' := leading_relation hz hz' he ha hi hmin hw
    rw [sum_w I hsub] at hw'
    have hcw := hc w (by rw [sum_w _ (Finset.subset_univ _), hw'])
    rw [sum_w _ (Finset.subset_univ _)] at hcw
    have hres := residual_relation (r := r) hz (fun j hj => he j (hsub hj))
      (remove_offsets hmin hsub hd hw')
    have hlt : I \ J ⊂ I :=
      (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        ⟨i,hi,fun hi' => (Finset.mem_sdiff.mp hi').2 hiJ⟩
    have hrest := ih (I \ J) hlt (fun j hj => he j (Finset.sdiff_subset hj))
      (by rw [Finset.sum_sdiff_eq_sub hsub, ha, hres, sub_zero])
      (fun j hj => hs j (Finset.sdiff_subset hj))
    have hM : ∀ᶠ n in s.along, ∀ j ∈ J, M n (e j n) = M n (e i n) := by
      refine (eventually_all_finset J).mpr fun j hj => ?_
      filter_upwards [hmin, hd, hs i hi (d j)] with n h₁ h₂ h₃
      rwa [← h₂ j hj, Nat.add_sub_of_le (h₁ j (hsub hj))] at h₃
    filter_upwards [hrest, remove_offsets hmin hsub hd hcw, hM] with n h₁ h₂ h₃
    rw [← Finset.sum_sdiff hsub, h₁, zero_add]
    rw [← zero_mul (M n (e i n)), ← h₂, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [h₃ j hj]

end TruthMines.LacunarySeries
