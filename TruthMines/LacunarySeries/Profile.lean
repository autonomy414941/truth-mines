module

public import TruthMines.LacunarySeries.Term
public import TruthMines.LacunarySeries.Isolation

/-!
# Exponents at a moving scale

Normalize exponents by a common scale and retain their positive finite
limits along an ultrafilter. Each limit determines a unique index sequence
up to eventual equality. On any compact interval away from zero whose
endpoints are not limits, these indices enumerate the entire window.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open Filter Real
open scoped Classical Topology

/-- Positive exponents with Hadamard gaps. -/
structure Hadamard (u : ℕ → ℕ) (ρ : ℝ) : Prop where
  gt : 1 < ρ
  pos : ∀ k, 0 < u k
  step : ∀ k, ρ * u k ≤ (u (k+1) : ℝ)

variable {u : ℕ → ℕ} {ρ : ℝ} {s : Scale}

theorem Hadamard.strictMono (hu : Hadamard u ρ) : StrictMono u := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h := (lt_mul_of_one_lt_left (Nat.cast_pos.mpr (hu.pos k)) hu.gt).trans_le (hu.step k)
  exact_mod_cast h

theorem Hadamard.gap (hu : Hadamard u ρ) {k l : ℕ} (h : k < l) :
    ρ * u k ≤ (u l : ℝ) :=
  (hu.step k).trans (Nat.cast_le.mpr (hu.strictMono.monotone h))

theorem Hadamard.grows (hu : Hadamard u ρ) :
    Tendsto (fun k => (u k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hu.strictMono.tendsto_atTop

def Hadamard.scale (hu : Hadamard u ρ) : Scale where
  sample := hyperfilter ℕ
  t n := u n
  grows := hu.grows.mono_left Nat.hyperfilter_le_atTop

/-- The positive finite limits of normalized exponents. -/
def profile (u : ℕ → ℕ) (s : Scale) : Set ℝ :=
  {r | 0 < r ∧ ∃ k : ℕ → ℕ, Tendsto (fun n => (u (k n) : ℝ) / s.t n) s.along (𝓝 r)}

theorem Hadamard.one_mem (hu : Hadamard u ρ) : 1 ∈ profile u hu.scale := by
  refine ⟨zero_lt_one, id, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hu.scale.positive] with n hn
  exact (div_self hn.ne').symm

def index (u : ℕ → ℕ) (s : Scale) (r : ℝ) : ℕ → ℕ :=
  if h : r ∈ profile u s then h.2.choose else 0

def exponent (u : ℕ → ℕ) (s : Scale) (r : ℝ) (n : ℕ) : ℕ := u (index u s r n)

theorem normalized {r : ℝ} (hr : r ∈ profile u s) :
    Tendsto (fun n => (exponent u s r n : ℝ) / s.t n) s.along (𝓝 r) := by
  simpa only [exponent, index, dite_eq_left hr] using hr.2.choose_spec

theorem exponent_grows {r : ℝ} (hr : r ∈ profile u s) :
    Tendsto (fun n => (exponent u s r n : ℝ)) s.along atTop := by
  refine tendsto_atTop_mono' _ ?_ (s.grows.const_mul_atTop (half_pos hr.1))
  filter_upwards [s.positive, (normalized hr).eventually_const_lt (half_lt_self hr.1)] with n ht hn
  exact ((lt_div_iff₀ ht).mp hn).le

theorem Hadamard.index_grows (hu : Hadamard u ρ) {r : ℝ} (hr : r ∈ profile u s) :
    Tendsto (index u s r) s.along atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [(exponent_grows hr).eventually (eventually_ge_atTop (u k : ℝ))] with n hn
  exact hu.strictMono.le_iff_le.mp (Nat.cast_le.mp hn)

theorem Hadamard.gaps (hu : Hadamard u ρ) (s : Scale) : Gaps (profile u s) ρ := by
  refine ⟨hu.gt, fun _ h => h.1, fun x hx y hy h => ?_⟩
  have he := (normalized hx).eventually_lt (normalized hy) h
  refine le_of_tendsto_of_tendsto ((normalized hx).const_mul ρ) (normalized hy) ?_
  filter_upwards [s.positive, he] with n ht hn
  have hi := hu.strictMono.lt_iff_lt.mp (Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right ht).mp hn))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hu.gap hi) ht.le

private theorem index_unique (hu : Hadamard u ρ) {k l : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun n => (u (k n) : ℝ) / s.t n) s.along (𝓝 r))
    (hl : Tendsto (fun n => (u (l n) : ℝ) / s.t n) s.along (𝓝 r)) : k =ᶠ[s.along] l := by
  have h := lt_mul_of_one_lt_left hr hu.gt
  filter_upwards [s.positive, hl.eventually_lt (hk.const_mul ρ) h,
    hk.eventually_lt (hl.const_mul ρ) h] with n ht h₁ h₂
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right ht] at h₁ h₂
  exact le_antisymm (le_of_not_gt fun h' => h₂.not_ge (hu.gap h'))
    (le_of_not_gt fun h' => h₁.not_ge (hu.gap h'))

theorem indices_differ {x y : ℝ} (hx : x ∈ profile u s) (hy : y ∈ profile u s)
    (h : x ≠ y) : ∀ᶠ n in s.along, exponent u s x n ≠ exponent u s y n := by
  have aux {a b : ℝ} (ha : a ∈ profile u s) (hb : b ∈ profile u s) (h : a < b) :
      ∀ᶠ n in s.along, exponent u s a n ≠ exponent u s b n := by
    filter_upwards [(normalized ha).eventually_lt (normalized hb) h] with n hn he
    exact hn.ne (by rw [he])
  rcases h.lt_or_gt with h | h
  · exact aux hx hy h
  · exact (aux hy hx h).mono fun _ he => he.symm

private theorem profile_compact {k : ℕ → ℕ} {a b : ℝ} (ha : 0 < a)
    (hk : ∀ᶠ n in s.along, (u (k n) : ℝ) / s.t n ∈ Set.Icc a b) :
    ∃ r ∈ profile u s ∩ Set.Icc a b,
      Tendsto (fun n => (u (k n) : ℝ) / s.t n) s.along (𝓝 r) := by
  let f := fun n => (u (k n) : ℝ) / s.t n
  obtain ⟨x, hx, hx'⟩ := isCompact_Icc.ultrafilter_le_nhds' (s.sample.map f) hk
  rw [Ultrafilter.coe_map] at hx'
  exact ⟨x, ⟨⟨ha.trans_le hx.1,k,hx'⟩,hx⟩,hx'⟩

/-- The window, including all its individual labels, is stable modulo
the ultrafilter. No assumption on an upper bound for gap ratios is made. -/
theorem Hadamard.enumerate (hu : Hadamard u ρ) {a b : ℝ} (ha : 0 < a)
    (ha' : a ∉ profile u s) (hb' : b ∉ profile u s)
    {A : Finset ℝ} (hA : ∀ r, r ∈ A ↔ r ∈ profile u s ∩ Set.Icc a b) :
    ∀ᶠ n in s.along, Set.InjOn (fun r => index u s r n) A ∧
      ∀ k, (a * s.t n < u k ∧ (u k : ℝ) ≤ b * s.t n) ↔
        ∃ r ∈ A, index u s r n = k := by
  have hi : ∀ᶠ n in s.along, Set.InjOn (fun r => index u s r n) A := by
    have hh : ∀ᶠ n in s.along, ∀ r ∈ A, ∀ r' ∈ A,
        index u s r n = index u s r' n → r = r' := by
      refine (eventually_all_finset A).mpr fun r hr => (eventually_all_finset A).mpr fun r' hr' => ?_
      by_cases h : r = r'
      · simp [h]
      filter_upwards [indices_differ ((hA r).mp hr).1 ((hA r').mp hr').1 h] with n hn he
      exact (hn (congrArg u he)).elim
    exact hh.mono fun _ hn _ hr _ hr' => hn _ hr _ hr'
  have hin : ∀ᶠ n in s.along, ∀ r ∈ A,
      (exponent u s r n : ℝ) / s.t n ∈ Set.Ioc a b := by
    refine (eventually_all_finset A).mpr fun r hr => ?_
    obtain ⟨hm,h₁,h₂⟩ := (hA r).mp hr
    exact (normalized hm).eventually (Ioc_mem_nhds
      (h₁.lt_of_ne (fun he => ha' (he.symm ▸ hm))) (h₂.lt_of_ne fun he => hb' (he ▸ hm)))
  have hout : ∀ᶠ n in s.along, ∀ k, (u k : ℝ) / s.t n ∈ Set.Icc a b →
      ∃ r ∈ A, index u s r n = k := by
    by_contra h
    let bad (n k : ℕ) := (u k : ℝ) / s.t n ∈ Set.Icc a b ∧ ¬∃ r ∈ A, index u s r n = k
    have he : ∀ᶠ n in s.along, ∃ k, bad n k := by
      filter_upwards [Ultrafilter.eventually_not.mpr h] with n hn
      simpa only [bad, not_forall, exists_prop] using hn
    let k (n : ℕ) := if h : ∃ k, bad n k then h.choose else 0
    have hk : ∀ᶠ n in s.along, bad n (k n) := he.mono fun n hn => by
      simpa only [k, dite_eq_left hn] using hn.choose_spec
    obtain ⟨r, hr, hlim⟩ := profile_compact (u := u) (k := k) ha (hk.mono fun _ hn => hn.1)
    obtain ⟨n, hn, hne⟩ := (hk.and (index_unique hu hr.1.1 (normalized hr.1) hlim)).exists
    exact hn.2 ⟨r, (hA r).mpr hr, hne⟩
  filter_upwards [s.positive, hi, hin, hout] with n ht hi' hin' hout'
  refine ⟨hi', fun k => ?_⟩
  rw [← lt_div_iff₀ ht, ← div_le_iff₀ ht]
  exact ⟨fun h => hout' k ⟨h.1.le, h.2⟩, fun ⟨r,hr,he⟩ => he ▸ hin' r hr⟩

end TruthMines.LacunarySeries
