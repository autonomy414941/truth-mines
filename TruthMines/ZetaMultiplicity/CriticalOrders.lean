module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
public import TruthMines.ZetaMultiplicity.ShortIntervals
public import TruthMines.ZetaMultiplicity.Abundance
public import TruthMines.ZetaMultiplicity.AllMultiplicities

/-!
# Multiplicities on the critical line

We first verify that the particular continuation used for orders
satisfies the series-based specification in the extended Riemann
hypothesis. We allow any continuation in the final statement.
-/

@[expose] public noncomputable section

open Finset Filter Real
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin ERH
open scoped MatrixGroups Classical Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

theorem zeta_specification : IsDedekindZeta K (zeta K) :=
  ⟨fun _ hs => (zeta_analytic K hs).differentiableAt.differentiableWithinAt, fun _ hs => zeta_eq K hs⟩

theorem onLine : OnLine := by
  intro K _ _ z hz
  obtain ⟨hl,hu⟩ := mult_strip K hz
  refine extended_riemann_hypothesis K (zeta K) (zeta_specification K) z hl hu ?_
  by_contra he
  have hn : z ≠ 1 := by rintro rfl; norm_num at hu
  exact hz ((ite_eq_left (And.intro hl hu)).trans ((order_zero_iff K hn).mpr he))

/-- A zero on the critical line with analytic order at least n. -/
def CriticalZero (Z : ℂ → ℂ) (n : ℕ) (z : ℂ) : Prop :=
  z.re = 1/2 ∧ Z z = 0 ∧ ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt Z z

theorem critical_transfer {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {n : ℕ} {z : ℂ} (hz : z.re = 1/2) (he : zeta K z = 0)
    (ho : ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (zeta K) z) :
    CriticalZero Z n z ∧ (meromorphicOrderAt Z z).untopD 0 = multiplicity K z := by
  have hn : z ∈ ({1}ᶜ : Set ℂ) := by change z ≠ 1; rintro rfl; norm_num at hz
  have hu := hZ.eqOn (zeta_specification K)
  have heq : meromorphicOrderAt Z z = meromorphicOrderAt (zeta K) z := by
    apply meromorphicOrderAt_congr
    apply EventuallyEq.filter_mono _ nhdsWithin_le_nhds
    filter_upwards [isOpen_compl_singleton.mem_nhds hn] with s hs using hu hs
  refine ⟨⟨hz,(hu hn).trans he,heq.symm ▸ ho⟩,?_⟩
  rw [heq,multiplicity,ite_eq_left (by rw [hz]; norm_num : 0 < z.re ∧ z.re < 1)]
  rfl

/-- Two quantitative conclusions for a fixed order threshold. -/
structure Frequent (Z : ℂ → ℂ) (n : ℕ) : Prop where
  spaced : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ S : Finset ℂ,
    c * (T * log T) ≤ S.card ∧ Spaced T S ∧ ∀ z ∈ S, |z.im| ≤ T ∧ CriticalZero Z n z
  local_mass : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∃ S : Finset ℂ,
    (∀ z ∈ S, |z.im-t| ≤ A / log (log t) ∧ CriticalZero Z n z) ∧
    c * log t / log (log t) ≤ ∑ z ∈ S, (((meromorphicOrderAt Z z).untopD 0 : ℤ) : ℝ)

theorem frequent_of_certified {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {n : ℕ} (h : 0 < certifiedDensity K n) : Frequent Z n := by
  constructor
  · obtain ⟨c,hc,he⟩ := many_of_density K (onLine K) (h.trans_le (certified_le _ _))
    refine ⟨c,hc,?_⟩
    filter_upwards [he] with T ht
    obtain ⟨S,hs,hsp,hu⟩ := ht
    refine ⟨S,hs,hsp,fun z hz => ?_⟩
    obtain ⟨ha,hb,hc,hd⟩ := hu z hz
    exact ⟨ha,(critical_transfer K hZ hb hc hd).1⟩
  · obtain ⟨A,c,hA,hc,he⟩ := short_intervals K onLine h
    refine ⟨A,c,hA,hc,?_⟩
    filter_upwards [he] with t ht
    obtain ⟨S,hu,hs⟩ := ht
    refine ⟨S,fun z hz => ?_,hs.trans_eq (sum_congr rfl fun z hz => ?_)⟩
    · obtain ⟨ha,hb,hc,hd⟩ := hu z hz
      exact ⟨ha,(critical_transfer K hZ hb hc hd).1⟩
    · obtain ⟨_,hb,hc,hd⟩ := hu z hz
      rw [(critical_transfer K hZ hb hc hd).2]

namespace Split

variable {F M : Type} [Field F] [Fintype F] [CharP F 2] [Field M] [NumberField M]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

/-- Every permutation multiplicity in every fixed field of an even
SL₂ action occurs as a lower bound for orders at many distinct,
well-separated zeros and in every sufficiently high short interval. -/
theorem frequent_constituent (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (H : Subgroup SL(2,F)) (i : Irr ℂ SL(2,F))
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta (subfield ρ H) Z) :
    Frequent Z ((cosetRep H).mult i) :=
  frequent_of_certified _ hZ (constituent_certificate ρ hρ H i)

end Split
end TruthMines.ZetaMultiplicity
