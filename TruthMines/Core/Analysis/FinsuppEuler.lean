-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.Analysis.FiniteProductSeries
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Absolutely convergent Euler expansions indexed by finitely supported exponents -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Analysis

open Function Filter
open scoped BigOperators Classical Topology

/-! ## Finite products of absolutely convergent local series -/

/-- Extend a finite tuple by zero. -/
def supportTupleEquiv {ι : Type} (s : Finset ι) :
    (s → ℕ) ≃ {e : ι →₀ ℕ // e.support ⊆ s} :=
  Finsupp.equivFunOnFinite.symm.trans (Finsupp.restrictSupportEquiv (s : Set ι) ℕ).symm

theorem hasSum_supported {R : Type*} {ι : Type} [NormedField R] [CompleteSpace R]
    (s : Finset ι) (f : ι → ℕ → R) (hf₀ : ∀ i, f i 0 = 1)
    (hf : ∀ i, Summable fun k => ‖f i k‖) :
    HasSum (fun e : {e : ι →₀ ℕ // e.support ⊆ s} => e.1.prod f)
      (∏ i ∈ s, ∑' k, f i k) ∧
    Summable (fun e : {e : ι →₀ ℕ // e.support ⊆ s} => ‖e.1.prod f‖) := by
  let E := supportTupleEquiv s
  have he (b : s → ℕ) : (E b).1.prod f = ∏ i : s, f i (b i) := by
    rw [Finsupp.prod_of_support_subset (E b).1 (E b).2 _ (fun v _ => hf₀ v),
      ← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    exact congrFun (E.symm_apply_apply b) i
  obtain ⟨hh, hn⟩ := TruthMines.Core.Analysis.hasSum_finitePi s (fun i k => f i k) (fun i => hf i)
  rw [← Finset.prod_coe_sort s (fun i => ∑' k, f i k)]
  exact ⟨E.hasSum_iff.mp (hh.congr_fun he),
    E.summable_iff.mp (hn.congr fun b => congrArg norm (he b).symm)⟩

/-- Absolute summability of the positive-exponent masses is sufficient for the
full ideal-indexed Euler expansion, not just convergence of its Euler product. -/
theorem hasSum_finsupp_euler {R : Type*} {ι : Type} [NormedField R] [CompleteSpace R]
    (f : ι → ℕ → R) (hf₀ : ∀ i, f i 0 = 1)
    (hf : ∀ i, Summable fun k => ‖f i k‖)
    (htail : Summable fun i => ∑' k : ℕ, ‖f i (k + 1)‖)
    {L : R} (hprod : HasProd (fun i => ∑' k, f i k) L) :
    HasSum (fun e : ι →₀ ℕ => e.prod f) L := by
  let F (e : ι →₀ ℕ) := e.prod f
  let tail (i : ι) := ∑' k : ℕ, ‖f i (k + 1)‖
  have htailpos (i : ι) : 0 ≤ tail i := tsum_nonneg fun _ => norm_nonneg _
  have hnorm (e : ι →₀ ℕ) : ‖F e‖ = e.prod (fun i k => ‖f i k‖) := by
    unfold F Finsupp.prod
    exact norm_prod _ _
  have hsum : Summable (fun e : ι →₀ ℕ => ‖F e‖) := by
    refine summable_of_sum_le (fun e => norm_nonneg _) (c := Real.exp (∑' i, tail i)) fun t => ?_
    let s := t.biUnion Finsupp.support
    let g : t ↪ {e : ι →₀ ℕ // e.support ⊆ s} :=
      ⟨fun e => ⟨e.1, fun v hv => Finset.mem_biUnion.mpr ⟨e.1,e.2,hv⟩⟩,
        fun _ _ h => Subtype.ext (congrArg (fun z : {e : ι →₀ ℕ // e.support ⊆ s} => z.1) h)⟩
    have hnormsum := (hasSum_supported s (fun i k => ‖f i k‖)
      (fun i => by rw [hf₀, norm_one])
      (fun i => (hf i).congr fun k => (norm_norm _).symm)).1
    have hbound : (∑ e ∈ t, ‖F e‖) ≤ ∏ i ∈ s, ∑' k, ‖f i k‖ := by
      rw [← hnormsum.tsum_eq]
      rw [← Finset.sum_attach t]
      change (∑ e ∈ t.attach, ‖F e.1‖) ≤ _
      simp_rw [hnorm]
      exact (Finset.sum_map t.attach g
        (fun e => e.1.prod (fun i k => ‖f i k‖))).symm.le.trans
          (hnormsum.summable.sum_le_tsum (t.attach.map g) (fun e _ =>
            Finset.prod_nonneg fun _ _ => norm_nonneg _))
    refine hbound.trans ?_
    have hf1 (i : ι) : (∑' k, ‖f i k‖) = 1 + tail i := by
      rw [(hf i).tsum_eq_zero_add, hf₀, norm_one]
    simp_rw [hf1]
    calc
      _ ≤ ∏ i ∈ s, Real.exp (tail i) :=
        Finset.prod_le_prod₀ (fun i _ => by linarith [htailpos i])
          (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (tail i))
      _ = Real.exp (∑ i ∈ s, tail i) := by rw [Real.exp_sum]
      _ ≤ Real.exp (∑' i, tail i) := Real.exp_le_exp.mpr
        (htail.sum_le_tsum s (fun i _ => htailpos i))
  let G (s : Finset ι) (e : ι →₀ ℕ) := if e.support ⊆ s then F e else 0
  have hlim : Tendsto (fun s : Finset ι => ∑' e, G s e) atTop (𝓝 (∑' e, F e)) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro e
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop e.support] with s hs
      simp [G, hs]
    · exact Eventually.of_forall fun s e => by unfold G; split_ifs <;> simp
  have heq (s : Finset ι) : (∑' e, G s e) = ∏ i ∈ s, ∑' k, f i k := by
    rw [← (hasSum_supported s f hf₀ hf).1.tsum_eq]
    calc
      _ = ∑' e, ({e : ι →₀ ℕ | e.support ⊆ s} : Set (ι →₀ ℕ)).indicator F e :=
        tsum_congr fun e => by by_cases h : e.support ⊆ s <;> simp [G, Set.indicator, h]
      _ = _ := (tsum_subtype _ F).symm
  simp_rw [heq] at hlim
  have hsame : (∑' e, F e) = L := tendsto_nhds_unique hlim hprod
  exact hsame ▸ hsum.of_norm.hasSum

end TruthMines.Core.Analysis
