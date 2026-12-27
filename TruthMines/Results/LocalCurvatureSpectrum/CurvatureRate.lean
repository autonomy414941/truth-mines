module

public import TruthMines.Results.LocalCurvatureSpectrum.Statement
public import TruthMines.Results.LocalCurvatureSpectrum.OrdinaryMean
public import TruthMines.Results.LocalBettiGrowth.GrowthBound

@[expose] public noncomputable section

namespace TruthMines.Results.LocalCurvatureSpectrum

open LocalBettiGrowth CategoryTheory Filter Finset
open scoped ENNReal Topology

universe u

abbrev growthRoot (b : ℕ → ℕ) (n : ℕ) : ℝ≥0∞ :=
  (b n : ℝ≥0∞) ^ ((n:ℝ)⁻¹)

abbrev sequenceCurvature (b : ℕ → ℕ) : ℝ≥0∞ :=
  Filter.limsup (growthRoot b) atTop

/-- Taking the positive nth power recovers the actual natural coefficient. -/
theorem growthRoot_pow (b : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    (growthRoot b n)^n=(b n:ℝ≥0∞) := by
  rw [← ENNReal.rpow_natCast]
  change ((b n:ℝ≥0∞)^((n:ℝ)⁻¹))^(n:ℝ)=_
  rw [← ENNReal.rpow_mul,inv_mul_cancel₀ (by exact_mod_cast hn.ne'),ENNReal.rpow_one]

/-- A finite positive curvature gives the required subexponential upper
bound after removal of that exact rate. The prefix is absorbed by one
finite constant; no ratio bound is used. -/
theorem upper_of_curvature (b : ℕ → ℕ) {r : ℝ≥0∞} (hr0 : r≠0) (hrtop : r≠⊤)
    (he : sequenceCurvature b=r) :
    SubexpUpper (normalized (fun n => (b n:ℝ)) r.toReal) := by
  intro γ hγ
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  let t := r.toReal*γ
  have ht : 0 < t := mul_pos hr (by linarith)
  have hs : r < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hrtop]
    apply (ENNReal.ofReal_lt_ofReal_iff ht).2
    dsimp [t]
    nlinarith
  have hf : ∀ᶠ n in atTop, growthRoot b n < ENNReal.ofReal t :=
    eventually_lt_of_limsup_lt (show Filter.limsup (growthRoot b) atTop < ENNReal.ofReal t by
      change sequenceCurvature b < _
      rw [he]
      exact hs)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let L := max N 1
  have htail : ∀ n≥L, (b n:ℝ) ≤ t^n := by
    intro n hn
    have hn0 : 0 < n := by dsimp [L] at hn; omega
    have hroot := hN n (by dsimp [L] at hn; omega)
    have hp := (ENNReal.rpow_lt_rpow_iff (show (0:ℝ) < n by exact_mod_cast hn0)).2 hroot
    rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast,growthRoot_pow b n hn0] at hp
    have h := ENNReal.toReal_mono (by simp) hp.le
    simpa [ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.le] using h
  let C : ℝ := 1+∑ j∈range L, (b j:ℝ)/t^j
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (sum_nonneg (fun j _ => div_nonneg (Nat.cast_nonneg (b j)) (pow_nonneg ht.le j)))
  have hbound (n : ℕ) : (b n:ℝ) ≤ C*t^n := by
    by_cases hn : n<L
    · have h : (b n:ℝ)/t^n ≤ ∑ j∈range L, (b j:ℝ)/t^j :=
        single_le_sum (fun j _ => div_nonneg (Nat.cast_nonneg (b j)) (pow_nonneg ht.le j)) (mem_range.mpr hn)
      apply (div_le_iff₀ (pow_pos ht _)).mp
      dsimp [C]
      linarith
    · exact (htail n (by omega)).trans (by
        simpa using mul_le_mul_of_nonneg_right hC (pow_nonneg ht.le n))
  refine ⟨C,by linarith,fun n => ?_⟩
  apply (div_le_iff₀ (pow_pos hr n)).mpr
  exact (hbound n).trans_eq (by dsimp [t]; rw [mul_pow]; ring)

theorem lower_of_curvature (b : ℕ → ℕ) {r : ℝ≥0∞} (hr0 : r≠0) (hrtop : r≠⊤)
    (he : sequenceCurvature b=r) :
    SubexpLower (normalized (fun n => (b n:ℝ)) r.toReal) := by
  intro η hη hη' K
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  let t := r.toReal*η
  have ht : 0 < t := mul_pos hr hη
  have hs : ENNReal.ofReal t < r := by
    rw [← ENNReal.ofReal_toReal hrtop]
    apply (ENNReal.ofReal_lt_ofReal_iff hr).2
    dsimp [t]
    nlinarith
  have hf : ∃ᶠ n in atTop, ENNReal.ofReal t < growthRoot b n :=
    frequently_lt_of_lt_limsup (h := show ENNReal.ofReal t < Filter.limsup (growthRoot b) atTop by
      change _ < sequenceCurvature b
      rw [he]
      exact hs)
  obtain ⟨n,hn,hnroot⟩ := frequently_atTop.mp hf (max K 1)
  have hn0 : 0 < n := by omega
  have hp := (ENNReal.rpow_lt_rpow_iff (show (0:ℝ) < n by exact_mod_cast hn0)).2 hnroot
  rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast,growthRoot_pow b n hn0] at hp
  have h := ENNReal.toReal_mono (by simp) hp.le
  have h' : t^n ≤ (b n:ℝ) := by simpa [ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.le] using h
  refine ⟨n,by omega,?_⟩
  apply (le_div_iff₀ (pow_pos hr _)).2
  exact (show η^n*r.toReal^n=t^n by dsimp [t]; rw [mul_pow]; ring).trans_le h'

/-- A zero tail has zero curvature. -/
theorem curvature_zero_of_tail (b : ℕ → ℕ) (N : ℕ) (h : ∀ n≥N, b n=0) :
    sequenceCurvature b=0 := by
  have he : growthRoot b =ᶠ[atTop] (fun _ => (0:ℝ≥0∞)) := by
    refine eventually_atTop.mpr ⟨max N 1,fun n hn => ?_⟩
    change (b n:ℝ≥0∞)^((n:ℝ)⁻¹)=0
    rw [h n (by omega),Nat.cast_zero,ENNReal.zero_rpow_of_pos]
    exact inv_pos.mpr (by exact_mod_cast (show 0<n by omega))
  change Filter.limsup (growthRoot b) atTop=0
  rw [Filter.limsup_congr he,Filter.limsup_const]

theorem curvature_one_le (b : ℕ → ℕ) (hb : ∀ n, 0<b n) :
    1≤sequenceCurvature b := by
  have h : ∀ᶠ n : ℕ in atTop, (1:ℝ≥0∞) ≤ growthRoot b n := by
    filter_upwards [] with n
    change 1 ≤ (b n:ℝ≥0∞)^((n:ℝ)⁻¹)
    rw [← ENNReal.one_rpow ((n:ℝ)⁻¹)]
    exact ENNReal.rpow_le_rpow (by exact_mod_cast Nat.succ_le_iff.mpr (hb n)) (by positivity)
  exact le_limsup_of_frequently_le h.frequently


variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem betti_eq_rank (X : FiniteMod R) (n : ℕ) :
    betti R X.obj n=X.rank n := by
  unfold betti bettiLength
  change (Module.length R (((CategoryTheory.Tor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (IsLocalRing.ResidueField R))).obj X.obj)).toNat=X.rank n
  rw [X.tor_length,ENat.toNat_natCast]

theorem curvature_eq_rank (X : FiniteMod R) :
    curvature R X.obj=sequenceCurvature (X.rank) := by
  unfold curvature
  congr 1
  funext n
  rw [betti_eq_rank]

/-- A representative of a finite positive realized curvature, with the
verified exponential-rate facts needed for the mean. -/
structure RatedModule (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] where
  X : FiniteMod R
  r : ℝ
  one_le : 1≤r
  positive : ∀ n, 0<(X.rank n:ℝ)
  upper : SubexpUpper (normalized (bettiSeq X) r)
  lower : SubexpLower (normalized (bettiSeq X) r)

namespace RatedModule

variable (M : RatedModule R)

theorem rate_pos : 0<M.r := lt_of_lt_of_le zero_lt_one M.one_le

def mean : RateMean (envelope (bettiSeq M.X) M.r) M.r :=
  Classical.choice (exists_envelopeRateMean M.positive M.rate_pos M.upper M.lower)

/-- Extract the genuine module and its verified rate from a point of the
curvature spectrum different from zero and infinity. -/
theorem exists_of_mem {r : ℝ≥0∞} (h : r∈curvatureSpectrum R) (hr0 : r≠0) (hrt : r≠⊤) :
    ∃ M : RatedModule R, M.r=r.toReal := by
  obtain ⟨N,hN,hc⟩ := h
  let X : FiniteMod R := ⟨N,hN⟩
  have he : sequenceCurvature X.rank=r := (curvature_eq_rank X).symm.trans hc
  have hp : ∀ n, 0<X.rank n := by
    intro n
    by_contra! hn
    have hz := X.rank_zero_tail n (by omega)
    exact hr0 (he.symm.trans (curvature_zero_of_tail X.rank n hz))
  have h1 : 1≤r := he ▸ curvature_one_le X.rank hp
  let M : RatedModule R := {
    X := X
    r := r.toReal
    one_le := by simpa using ENNReal.toReal_mono hrt h1
    positive := fun n => by exact_mod_cast hp n
    upper := upper_of_curvature X.rank hr0 hrt he
    lower := lower_of_curvature X.rank hr0 hrt he }
  exact ⟨M,rfl⟩

end RatedModule

end TruthMines.Results.LocalCurvatureSpectrum
