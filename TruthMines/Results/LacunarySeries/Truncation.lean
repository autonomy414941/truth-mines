module

public import TruthMines.Results.LacunarySeries.Local
public import TruthMines.Results.LacunarySeries.Cuts

/-!
# From normalized exponents to exact finite sums

An interval of comparable exponents has a finite enumeration in terms
of its positive labels. A moving cut whose distance to every support
tends to infinity preserves all the cancellations at these labels.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {ι : Type} {s : Scale} {z : ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
  {c : ι → PeriodComplex}

private def initial (x : ℕ → ℝ) (n k : ℕ) : ℂ := if (k : ℝ) ≤ x n then 1 else 0

private theorem initial_stable {x : ℕ → ℝ}
    (hx : ∀ D, ∀ᶠ n in s.along, Clear u D (x n)) : ShiftStable s u (initial x) := by
  intro i k
  filter_upwards [hx ((k : ℝ) + 1)] with n hn l
  have he : ((u i l + k : ℕ) : ℝ) ≤ x n ↔ (u i l : ℝ) ≤ x n := by
    rw [Nat.cast_add]
    refine ⟨fun h => by linarith [(Nat.cast_nonneg (α := ℝ) k)], fun h => ?_⟩
    have hh := hn i l
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
    linarith
  simp only [initial,he]

private theorem prefix_at_cut {v : ℕ → ℕ} {q a b : ℝ} (hv : Hadamard v q)
    (ha : 0 < a) (ha' : a ∉ profile v s) (hb' : b ∉ profile v s)
    {A : Finset ℝ} (hA : ∀ r, r ∈ A ↔ r ∈ profile v s ∩ Set.Icc a b)
    {x : ℕ → ℝ} (hx : ∀ᶠ n in s.along, x n ∈ Set.Icc (a * s.t n) (b * s.t n))
    (g : ℕ → ℂ) :
    ∀ᶠ n in s.along,
      (∑ k ∈ Finset.range (hv.cut (a * s.t n)), g k) +
        ∑ r ∈ A, g (index v s r n) * initial x n (exponent v s r n) =
      ∑ k ∈ Finset.range (hv.cut (x n)), g k := by
  filter_upwards [hv.enumerate ha ha' hb' hA, hx] with n hn hxn
  have hxy : hv.cut (a * s.t n) ≤ hv.cut (x n) := by
    exact le_of_not_gt fun h => (lt_irrefl _ (hv.lt_cut.mpr ((hv.lt_cut.mp h).trans hxn.1)))
  let B := A.filter fun r => (exponent v s r n : ℝ) ≤ x n
  have he : Finset.Ico (hv.cut (a * s.t n)) (hv.cut (x n)) =
      B.image (fun r => index v s r n) := by
    ext i
    rw [Finset.mem_Ico, Finset.mem_image, ← not_lt, hv.lt_cut, hv.lt_cut, not_le]
    constructor
    · rintro ⟨hl,hr⟩
      obtain ⟨r,hr',rfl⟩ := (hn.2 _).mp ⟨hl,hr.trans hxn.2⟩
      exact ⟨r,Finset.mem_filter.mpr ⟨hr',hr⟩,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨hr',hr''⟩ := Finset.mem_filter.mp hr
      exact ⟨((hn.2 _).mpr ⟨r,hr',rfl⟩).1,hr''⟩
  have hs := Finset.sum_range_add_sum_Ico g hxy
  rw [he, Finset.sum_image (hn.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))] at hs
  rw [Finset.sum_filter] at hs
  refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_)) hs
  intro r _
  simp only [initial,exponent]
  by_cases hh : (v (index v s r n) : ℝ) ≤ x n <;> simp only [hh, ite_true, ite_false, mul_one, mul_zero]

variable [Fintype ι]

/-- The selected terms cancel at each label and every scale, including
after multiplication by a cutoff invariant under fixed shifts. -/
def BalancedTerms (u : ι → ℕ → ℕ) (g : ι → ℕ → ℂ) : Prop :=
  ∀ (s : Scale) (r : ℝ), r ∈ labels u s →
    ∀ M, ShiftStable s u M → ∀ᶠ n in s.along,
      ∑ i, (if r ∈ profile (u i) s then
        g i (index (u i) s r n) * M n (exponent (u i) s r n) else 0) = 0

def partialSum (hu : ∀ i, Hadamard (u i) (ρ i)) (g : ι → ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ i, ∑ k ∈ Finset.range ((hu i).cut x), g i k

variable {g : ι → ℕ → ℂ}

theorem partialSum_tendsto (hu : ∀ i, Hadamard (u i) (ρ i)) (hg : ∀ i, Summable (g i)) :
    Tendsto (partialSum hu g) atTop (𝓝 (∑ i, ∑' k, g i k)) := by
  unfold partialSum
  refine tendsto_finsetSum _ fun i _ => ?_
  have hcut : Tendsto (hu i).cut atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (u i k : ℝ)] with x hx
    exact ((hu i).lt_cut.mpr hx).le
  exact (hg i).hasSum.tendsto_sum_nat.comp hcut

private theorem BalancedTerms.cut (h : BalancedTerms u g) (hu : ∀ i, Hadamard (u i) (ρ i))
    {a b : ℝ} (ha : 0 < a) (ha' : a ∉ labels u s) (hb' : b ∉ labels u s)
    {x : ℕ → ℝ} (hx : ∀ᶠ n in s.along, x n ∈ Set.Icc (a * s.t n) (b * s.t n))
    (hx' : ∀ D, ∀ᶠ n in s.along, Clear u D (x n)) :
    ∀ᶠ n in s.along, partialSum hu g (a * s.t n) = partialSum hu g (x n) := by
  let A := ((labels_discrete hu s).window (b := b) ha).toFinset
  have hA (r : ℝ) : r ∈ A ↔ r ∈ labels u s ∩ Set.Icc a b := Set.Finite.mem_toFinset _
  let M := initial x
  let f (n : ℕ) (r : ℝ) (i : ι) :=
    if r ∈ profile (u i) s then
      g i (index (u i) s r n) * M n (exponent (u i) s r n) else 0
  have hz : ∀ᶠ n in s.along, ∀ r ∈ A, ∑ i, f n r i = 0 :=
    (eventually_all_finset A).mpr fun r hr => h s r ((hA r).mp hr).1 M (initial_stable hx')
  have hp (i : ι) : ∀ᶠ n in s.along,
      (∑ k ∈ Finset.range ((hu i).cut (a * s.t n)), g i k) +
          ∑ r ∈ A, f n r i =
        ∑ k ∈ Finset.range ((hu i).cut (x n)), g i k := by
    let B := A.filter fun r => r ∈ profile (u i) s
    have inc : profile (u i) s ⊆ labels u s := Set.subset_iUnion (fun j => profile (u j) s) i
    have hB (r : ℝ) : r ∈ B ↔ r ∈ profile (u i) s ∩ Set.Icc a b := by
      rw [Finset.mem_filter, hA]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨inc h.1,h.2⟩,h.1⟩⟩
    simpa only [B, f, M, Finset.sum_filter] using
      prefix_at_cut (hu i) ha (fun h => ha' (inc h)) (fun h => hb' (inc h)) hB hx (g i)
  filter_upwards [hz, eventually_all.mpr hp] with n hn hp'
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hp' i)
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := A),
    Finset.sum_eq_zero hn, add_zero] at he
  exact he

/-- Uniformity in the choice of two comparable cutoffs. Otherwise a
sequence of failures would give one scale with two incompatible sums. -/
theorem BalancedTerms.comparable (h : BalancedTerms u g) (hu : ∀ i, Hadamard (u i) (ρ i)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y, D ≤ x → x ≤ y → y ≤ 4*x → Clear u D x → Clear u D y →
      partialSum hu g x = partialSum hu g y := by
  by_contra! hbad
  choose x y hx hxy hy hcx hcy hn using fun n : ℕ => hbad n (Nat.cast_nonneg n)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ).toFilter atTop :=
    tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
  let s : Scale := ⟨hyperfilter ℕ,x,tendsto_atTop_mono hx ht⟩
  have g := labels_discrete hu s
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := (Set.Ioo_infinite (show (1:ℝ)/2 < 1 by norm_num)).exists_notMem_finite
    (g.window (by norm_num : (0:ℝ) < 1/2) (b := 1))
  obtain ⟨b,⟨hb,hb'⟩,hb''⟩ := (Set.Ioo_infinite (show (4:ℝ) < 5 by norm_num)).exists_notMem_finite
    (g.window (by norm_num : (0:ℝ) < 4) (b := 5))
  have hcut (w : ℕ → ℝ) := h.cut (x := w) hu (by linarith : 0 < a) (s := s) (b := b)
    (fun h => ha'' ⟨h,ha.le,ha'.le⟩) (fun h => hb'' ⟨h,hb.le,hb'.le⟩)
  have hX (n : ℕ) : a * s.t n ≤ x n :=
    mul_le_of_le_one_left ((Nat.cast_nonneg _).trans (hx n)) ha'.le
  have hY (n : ℕ) : y n ≤ b * s.t n :=
    (hy n).trans (mul_le_mul_of_nonneg_right hb.le ((Nat.cast_nonneg _).trans (hx n)))
  have he := hcut x (.of_forall fun n => ⟨hX n, (hxy n).trans (hY n)⟩)
    (fun D => (ht.eventually (eventually_ge_atTop D)).mono fun n h i k => h.trans (hcx n i k))
  have he' := hcut y (.of_forall fun n => ⟨(hX n).trans (hxy n),hY n⟩)
    (fun D => (ht.eventually (eventually_ge_atTop D)).mono fun n h i k => h.trans (hcy n i k))
  obtain ⟨n,h₁,h₂⟩ := (he.and he').exists
  exact hn n (h₁.symm.trans h₂)

/-- Joint prefix through the real cutoff `x`, with weights in the period field. -/
def truncation (hu : ∀ i, Hadamard (u i) (ρ i)) (z : ℂ) (c : ι → PeriodComplex) (x : ℝ) : ℂ :=
  ∑ i, ∑ k ∈ Finset.range ((hu i).cut x), z ^ u i k * (c i : ℂ)

theorem truncation_mem (hu : ∀ i, Hadamard (u i) (ρ i)) (hz : z ∈ PeriodComplex)
    (c : ι → PeriodComplex) (x : ℝ) : truncation hu z c x ∈ PeriodComplex :=
  sum_mem fun i _ => sum_mem fun _ _ => mul_mem (pow_mem hz _) (c i).property

theorem truncation_tendsto (hu : ∀ i, Hadamard (u i) (ρ i)) (hz : ‖z‖ < 1)
    (c : ι → PeriodComplex) :
    Tendsto (truncation hu z c) atTop (𝓝 (∑ i, gapValue z (u i) * (c i : ℂ))) := by
  have ht := partialSum_tendsto (g := fun i k => z ^ u i k * (c i : ℂ)) hu
    (fun i => ((summable_geometric_of_norm_lt_one hz).comp_injective
      (hu i).strictMono.injective).mul_right _)
  simp only [tsum_mul_right] at ht
  exact ht

theorem Balanced.comparable (h : Balanced z u c) (hu : ∀ i, Hadamard (u i) (ρ i)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x y, D ≤ x → x ≤ y → y ≤ 4*x → Clear u D x → Clear u D y →
      truncation hu z c x = truncation hu z c y :=
  BalancedTerms.comparable (g := fun i k => z ^ u i k * (c i : ℂ)) h hu

end TruthMines.LacunarySeries
