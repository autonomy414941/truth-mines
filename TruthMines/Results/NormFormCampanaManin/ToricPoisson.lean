module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
public import TruthMines.Core.NumberTheory.Arith.SUnitDirichlet
public import TruthMines.Core.NumberTheory.Arith.Thesis.FourierSeries
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.Core.NumberTheory.Arith.Thesis.Measure
public import TruthMines.Results.NormFormCampanaManin.NormTorusHeight
public import TruthMines.Results.NormFormCampanaManin.OrbitExponent
public import TruthMines.Results.NormFormCampanaManin.OrbitGrossencharTransfer
public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Local

/-!
# Cocompact Toric Quotient `G_T = V_T × D_T`, Character Lift, and Adelic Toric Poisson Summation

This module constructs the locally compact abelian toric quotient

`G_T = ArchToricSpace K E × DiscToricSpace ω S hS_bad`

obtained from `Idele E` by quotienting out:
1. the archimedean maximal compact subgroup `K_∞ = ∏_{w ∣ ∞_E} {z ∈ E_wˣ : ‖z‖ = 1}` together
   with fiberwise positive archimedean base scaling from `Idele K`, leaving the product of
   `(n_v - 1)`-dimensional real hyperplanes `ArchToricSpace K E`; and
2. at every finite place `v : FinPlace K`, the local base scaling `K_vˣ` and the compact open
   Weil-height level subgroup `localCompactLevel ω S hS_bad v`, leaving the countable discrete
   direct-sum group `DiscToricSpace ω S hS_bad = ⨁_{v : FinPlace K} LocalDiscQuot ω S hS_bad v`.

Both the Batyrev–Tschinkel anticanonical toric height `globalToricHeight K E` and the weak Campana
indicator `globalCampanaIndicator ω m S` factor cleanly through `ideleToToric : Idele E → G_T`.
On `T(K) = TorusPoint K E = Eˣ / Kˣ`, the induced homomorphism `torusToToric` has finite kernel
`ker(torusToToric)` (controlling roots of unity modulo `Kˣ`, such as `{±1, ±i} / {±1}` in
`ℚ(i)/ℚ`), and its image `toricLattice ≤ G_T` is a discrete cocompact lattice. Every continuous
unitary character of `G_T / toricLattice` lifts canonically to a spherical Größencharakter
`SphericalGrossenchar E`, and `Thesis.quotient_series` yields the exact toric Poisson summation
identity for the weak Campana height zeta series.
-/

open Filter Finset Function MeasureTheory NumberField Set
open scoped Classical Topology Pointwise ENNReal
open TruthMines.Core.NumberTheory.Arith

@[expose] public noncomputable section

namespace TruthMines.Results.NormFormCampanaManin

section ArchimedeanToricSpace

variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- Fiber `{w : InfinitePlace E // w.comap (algebraMap K E) = v}` of infinite places of `E`
above `v : InfinitePlace K`. -/
abbrev InfFiber (v : InfinitePlace K) : Type _ :=
  {w : InfinitePlace E // w.comap (algebraMap K E) = v}

instance (v : InfinitePlace K) : Fintype (InfFiber K E v) := Subtype.fintype _

instance (v : InfinitePlace K) : Nonempty (InfFiber K E v) := by
  let w₀ : Place.Above (algebraMap K E) (.inf v) := Classical.arbitrary _
  exact ⟨(infAboveEquiv (algebraMap K E) v).symm w₀⟩

/-- Chosen basepoint infinite place in `InfFiber K E v`. -/
def archBasepoint (v : InfinitePlace K) : InfFiber K E v :=
  Classical.arbitrary (InfFiber K E v)

/-- Punctured fiber `{w : InfFiber K E v // w ≠ archBasepoint K E v}` of cardinality `n_v - 1`. -/
abbrev RemInfFiber (v : InfinitePlace K) : Type _ :=
  {w : InfFiber K E v // w ≠ archBasepoint K E v}

instance (v : InfinitePlace K) : Fintype (RemInfFiber K E v) := Subtype.fintype _

/-- `(n_v - 1)`-dimensional real coordinate model of the zero-sum hyperplane at `v ∣ ∞_K`. -/
abbrev ArchToricFiber (v : InfinitePlace K) : Type _ :=
  RemInfFiber K E v → ℝ

/-- Global archimedean toric vector space `V_T = ∏_{v : InfinitePlace K} ℝ^{n_v - 1}`. -/
abbrev ArchToricSpace : Type _ :=
  ∀ v : InfinitePlace K, ArchToricFiber K E v

variable {K E}

/-- Zero-sum extension `(RemInfFiber K E v → ℝ) →ₗ[ℝ] (InfFiber K E v → ℝ)` reconstructing the
basepoint coordinate as `- ∑_{u ≠ w₀} x u`. -/
def extendZeroSum {v : InfinitePlace K} :
    ArchToricFiber K E v →ₗ[ℝ] (InfFiber K E v → ℝ) where
  toFun x w :=
    if h : w = archBasepoint K E v then - ∑ u : RemInfFiber K E v, x u else x ⟨w, h⟩
  map_add' x y := by
    ext w
    change _ = (if h : w = archBasepoint K E v then - ∑ u, x u else x ⟨w, h⟩) +
      (if h : w = archBasepoint K E v then - ∑ u, y u else y ⟨w, h⟩)
    split_ifs with h
    · simp [Finset.sum_add_distrib, neg_add_rev, add_comm]
    · rfl
  map_smul' c x := by
    ext w
    change _ = c * (if h : w = archBasepoint K E v then - ∑ u, x u else x ⟨w, h⟩)
    split_ifs with h
    · simp [← Finset.mul_sum]
    · rfl

lemma extendZeroSum_basepoint {v : InfinitePlace K} (x : ArchToricFiber K E v) :
    extendZeroSum x (archBasepoint K E v) = - ∑ u : RemInfFiber K E v, x u := by
  change (if h : archBasepoint K E v = archBasepoint K E v then _ else _) = _
  rw [dite_eq_left_iff]
  intro h
  exact (h rfl).elim

lemma extendZeroSum_ne {v : InfinitePlace K} (x : ArchToricFiber K E v)
    {w : InfFiber K E v} (hw : w ≠ archBasepoint K E v) :
    extendZeroSum x w = x ⟨w, hw⟩ := by
  change (if h : w = archBasepoint K E v then _ else x ⟨w, h⟩) = _
  split_ifs with h
  · exact (hw h).elim
  · rfl

lemma sum_extendZeroSum {v : InfinitePlace K} (x : ArchToricFiber K E v) :
    ∑ w : InfFiber K E v, extendZeroSum x w = 0 := by
  classical
  let w₀ := archBasepoint K E v
  rw [← Finset.add_sum_erase univ _ (mem_univ w₀), extendZeroSum_basepoint]
  have hrest : ∑ w ∈ univ.erase w₀, extendZeroSum x w = ∑ u : RemInfFiber K E v, x u := by
    refine Finset.sum_bij (fun w hw => (⟨w, (Finset.mem_erase.mp hw).1⟩ : RemInfFiber K E v))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h
      exact congrArg Subtype.val h
    · intro u _
      exact ⟨u.1, Finset.mem_erase.mpr ⟨u.2, mem_univ _⟩, Subtype.ext rfl⟩
    · intro w hw
      exact extendZeroSum_ne x (Finset.mem_erase.mp hw).1
  rw [hrest, neg_add_cancel]

lemma continuous_extendZeroSum {v : InfinitePlace K} :
    Continuous (extendZeroSum (K := K) (E := E) (v := v)) := by
  refine continuous_pi fun w => ?_
  by_cases hw : w = archBasepoint K E v
  · subst hw
    have hsum : Continuous (fun x : ArchToricFiber K E v => ∑ u : RemInfFiber K E v, x u) :=
      continuous_finsetSum univ fun u _ => continuous_apply u
    have hneg : Continuous (fun x : ArchToricFiber K E v => - ∑ u : RemInfFiber K E v, x u) :=
      continuous_neg.comp hsum
    simpa only [extendZeroSum_basepoint] using hneg
  · simpa only [extendZeroSum_ne _ hw] using continuous_apply (⟨w, hw⟩ : RemInfFiber K E v)

/-- In a Galois extension `E / K`, all infinite places `w ∈ InfFiber K E v` above `v` share the
same local degree `(Place.inf w.1).deg`. -/
lemma deg_eq_of_infFiber [IsGalois K E] {v : InfinitePlace K}
    (w₁ w₂ : InfFiber K E v) :
    (Place.inf w₁.1).deg = (Place.inf w₂.1).deg := by
  have hc : (Place.inf w₁.1).comap (algebraMap K E) = (Place.inf w₂.1).comap (algebraMap K E) := by
    rw [Place.comap_inf, Place.comap_inf, w₁.2, w₂.2]
  obtain ⟨g, hg⟩ := Place.exists_smul hc
  rw [← hg, Place.deg_smul]

lemma card_infFiber_mul_deg [IsGalois K E] (v : InfinitePlace K) :
    Fintype.card (InfFiber K E v) * (Place.inf (archBasepoint K E v).1).deg =
      Module.finrank K E * (Place.inf v).deg := by
  have hsum := sum_deg_above K E (.inf v)
  rw [← (infAboveEquiv (algebraMap K E) v).sum_comp] at hsum
  have hconst : ∑ w : InfFiber K E v, ((infAboveEquiv (algebraMap K E) v) w).1.deg =
      ∑ _w : InfFiber K E v, (Place.inf (archBasepoint K E v).1).deg := by
    refine Finset.sum_congr rfl fun w _ => ?_
    exact deg_eq_of_infFiber w (archBasepoint K E v)
  rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact hsum

/-- Logarithmic archimedean projection `Idele E → ArchToricSpace K E`, subtracting the fiber
average at each `v : InfinitePlace K`. -/
def archToricLog (t : Idele E) : ArchToricSpace K E :=
  fun v u =>
    Real.log ‖(t (.inf u.1.1) : (Place.inf u.1.1).Completion)‖ -
      (1 / (Fintype.card (InfFiber K E v) : ℝ)) *
        ∑ w : InfFiber K E v, Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖

@[simp]
lemma archToricLog_one : archToricLog (K := K) (E := E) 1 = 0 := by
  ext v u
  simp [archToricLog]

lemma archToricLog_mul (s t : Idele E) :
    archToricLog (K := K) (E := E) (s * t) =
      archToricLog (K := K) (E := E) s + archToricLog (K := K) (E := E) t := by
  ext v u
  dsimp only [archToricLog, Pi.add_apply]
  have hlog (w : InfinitePlace E) :
      Real.log ‖((s * t) (.inf w) : (Place.inf w).Completion)‖ =
        Real.log ‖(s (.inf w) : (Place.inf w).Completion)‖ +
          Real.log ‖(t (.inf w) : (Place.inf w).Completion)‖ := by
    change Real.log ‖(s (.inf w) : (Place.inf w).Completion) *
      (t (.inf w) : (Place.inf w).Completion)‖ = _
    rw [norm_mul, Real.log_mul (norm_pos_iff.mpr (s (.inf w)).ne_zero).ne'
      (norm_pos_iff.mpr (t (.inf w)).ne_zero).ne']
  simp_rw [hlog, Finset.sum_add_distrib]
  ring

lemma continuous_archToricLog :
    Continuous (archToricLog (K := K) (E := E)) := by
  refine continuous_pi fun v => continuous_pi fun u => ?_
  have hnorm (w : InfinitePlace E) :
      Continuous (fun t : Idele E => Real.log ‖(t (.inf w) : (Place.inf w).Completion)‖) := by
    refine Continuous.log ?_ (fun t => (norm_pos_iff.mpr (t (.inf w)).ne_zero).ne')
    exact continuous_norm.comp (Units.continuous_val.comp (Idele.continuous_eval (.inf w)))
  exact (hnorm u.1.1).sub (continuous_const.mul (continuous_finsetSum univ fun w _ => hnorm w.1))

lemma extendZeroSum_archToricLog (t : Idele E) (v : InfinitePlace K) (w : InfFiber K E v) :
    extendZeroSum (archToricLog (K := K) (E := E) t v) w =
      Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖ -
        (1 / (Fintype.card (InfFiber K E v) : ℝ)) *
          ∑ w' : InfFiber K E v, Real.log ‖(t (.inf w'.1) : (Place.inf w'.1).Completion)‖ := by
  let f (w' : InfFiber K E v) : ℝ :=
    Real.log ‖(t (.inf w'.1) : (Place.inf w'.1).Completion)‖ -
      (1 / (Fintype.card (InfFiber K E v) : ℝ)) *
        ∑ u : InfFiber K E v, Real.log ‖(t (.inf u.1) : (Place.inf u.1).Completion)‖
  change extendZeroSum (archToricLog (K := K) (E := E) t v) w = f w
  by_cases hw : w = archBasepoint K E v
  · subst hw
    let w₀ := archBasepoint K E v
    have hsum_f : ∑ w' : InfFiber K E v, f w' = 0 := by
      dsimp only [f]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      set N : ℝ := (Fintype.card (InfFiber K E v) : ℝ)
      have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [← mul_assoc, one_div, mul_inv_cancel₀ hN, one_mul, sub_self]
    have hsum_ext := sum_extendZeroSum (archToricLog (K := K) (E := E) t v)
    have hdiff : ∑ w' : InfFiber K E v,
        (extendZeroSum (archToricLog (K := K) (E := E) t v) w' - f w') =
        extendZeroSum (archToricLog (K := K) (E := E) t v) w₀ - f w₀ := by
      refine Finset.sum_eq_single w₀ (fun w' _ hw' => ?_) (fun h => (h (mem_univ w₀)).elim)
      rw [extendZeroSum_ne _ hw']
      exact sub_self (f w')
    rw [Finset.sum_sub_distrib, hsum_ext, hsum_f, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  · exact extendZeroSum_ne _ hw

lemma archToricLog_map_base (c : Idele K) :
    archToricLog (K := K) (E := E) (Idele.map (algebraMap K E) c) = 0 := by
  ext v u
  dsimp only [archToricLog, Pi.zero_apply]
  have hnorm (w : InfFiber K E v) :
      ‖((Idele.map (algebraMap K E) c) (.inf w.1) : (Place.inf w.1).Completion)‖ =
        ‖(c (.inf v) : (Place.inf v).Completion)‖ := by
    have hcw : (Place.inf w.1).comap (algebraMap K E) = Place.inf v := by
      rw [Place.comap_inf, w.2]
    rw [Idele.map_apply_of hcw, Place.norm_mapUnits]
  simp_rw [hnorm u.1]
  have hsum : (∑ w : InfFiber K E v,
      Real.log ‖((Idele.map (algebraMap K E) c) (.inf w.1) : (Place.inf w.1).Completion)‖) =
      (Fintype.card (InfFiber K E v) : ℝ) *
        Real.log ‖(c (.inf v) : (Place.inf v).Completion)‖ := by
    simp_rw [hnorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  set N : ℝ := (Fintype.card (InfFiber K E v) : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hN, one_mul, sub_self]

lemma archToricLog_eq_zero_of_norm_eq_one {t : Idele E}
    (ht : ∀ u : InfinitePlace E, ‖(t (.inf u) : (Place.inf u).Completion)‖ = 1) :
    archToricLog (K := K) (E := E) t = 0 := by
  ext v u
  simp [archToricLog, ht]

/-- Local archimedean Batyrev–Tschinkel height expressed directly on `ArchToricFiber K E v`. -/
def archToricHeightFiber (v : InfinitePlace K) (x : ArchToricFiber K E v) : ℝ :=
  Real.exp ((Module.finrank K E * (Place.inf v).deg : ℝ) *
    univ.sup' univ_nonempty (fun w : InfFiber K E v => extendZeroSum x w))

lemma one_le_archToricHeightFiber (v : InfinitePlace K) (x : ArchToricFiber K E v) :
    1 ≤ archToricHeightFiber v x := by
  unfold archToricHeightFiber
  rw [Real.one_le_exp_iff]
  refine mul_nonneg (by positivity) ?_
  by_contra! hneg
  have hsum_neg : ∑ w : InfFiber K E v, extendZeroSum x w < 0 := by
    refine Finset.sum_neg (fun w _ => ?_) univ_nonempty
    exact (le_sup' (fun w' : InfFiber K E v => extendZeroSum x w') (mem_univ w)).trans_lt hneg
  exact hsum_neg.ne (sum_extendZeroSum x)

lemma continuous_archToricHeightFiber (v : InfinitePlace K) :
    Continuous (archToricHeightFiber (K := K) (E := E) v) := by
  unfold archToricHeightFiber
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finset_sup'_real univ_nonempty fun w _ =>
    (continuous_apply w).comp continuous_extendZeroSum

/-- Exact identity between `localToricHeight K E (.inf v) t` and `archToricHeightFiber`. -/
lemma localToricHeight_inf_eq_archToricHeightFiber [IsGalois K E]
    (v : InfinitePlace K) (t : Idele E) :
    localToricHeight K E (.inf v) t =
      archToricHeightFiber v (archToricLog (K := K) (E := E) t v) := by
  have hpos : 0 < localToricHeight K E (.inf v) t :=
    zero_lt_one.trans_le (one_le_localToricHeight (.inf v) t)
  rw [← Real.exp_log hpos]
  unfold archToricHeightFiber
  congr 1
  unfold localToricHeight localToricHeightLocal
  set e := infAboveEquiv (algebraMap K E) v
  have hsup_pos : 0 < univ.sup' univ_nonempty
      (fun w : Place.Above (algebraMap K E) (.inf v) => ‖(t w.1 : w.1.Completion)‖) := by
    let w₀ : Place.Above (algebraMap K E) (.inf v) := Classical.arbitrary _
    exact (norm_pos_iff.mpr (t w₀.1).ne_zero).trans_le
      (le_sup' (fun z : Place.Above (algebraMap K E) (.inf v) => ‖(t z.1 : z.1.Completion)‖)
        (mem_univ w₀))
  have hden_pos : 0 < ∏ w : Place.Above (algebraMap K E) (.inf v),
      w.1.moduleCharacter (t w.1) :=
    prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (t w.1).ne_zero) _
  rw [Real.log_div (pow_pos hsup_pos _).ne' hden_pos.ne', Real.log_pow,
    Real.log_prod (fun w _ => (pow_pos (norm_pos_iff.mpr (t w.1).ne_zero) _).ne')]
  have hsup_eq : Real.log (univ.sup' univ_nonempty
      (fun w : Place.Above (algebraMap K E) (.inf v) => ‖(t w.1 : w.1.Completion)‖)) =
      univ.sup' univ_nonempty
        (fun w : InfFiber K E v => Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖) := by
    apply le_antisymm
    · rw [Real.log_le_iff_le_exp hsup_pos]
      refine sup'_le univ_nonempty _ fun w _ => ?_
      let w' : InfFiber K E v := e.symm w
      have hw' : Place.inf w'.1 = w.1 := by
        change (e w').1 = w.1
        rw [e.apply_symm_apply]
      have hle := le_sup'
        (fun u : InfFiber K E v => Real.log ‖(t (.inf u.1) : (Place.inf u.1).Completion)‖)
        (mem_univ w')
      have hexp := Real.exp_le_exp.mpr hle
      rw [Real.exp_log (norm_pos_iff.mpr (t (.inf w'.1)).ne_zero)] at hexp
      rw [← hw']
      exact hexp
    · refine sup'_le univ_nonempty _ fun w _ => ?_
      refine Real.log_le_log (norm_pos_iff.mpr (t (.inf w.1)).ne_zero) ?_
      exact le_sup'
        (fun z : Place.Above (algebraMap K E) (.inf v) => ‖(t z.1 : z.1.Completion)‖)
        (mem_univ (e w))
  have hden_eq : (∑ w : Place.Above (algebraMap K E) (.inf v),
      Real.log (w.1.moduleCharacter (t w.1))) =
      ((Place.inf (archBasepoint K E v).1).deg : ℝ) *
        ∑ w : InfFiber K E v, Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖ := by
    rw [← e.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change Real.log ((Place.inf w.1).moduleCharacter (t (.inf w.1))) = _
    rw [Place.moduleCharacter_def, Real.log_pow, deg_eq_of_infFiber w (archBasepoint K E v)]
  have hsup_shift : univ.sup' univ_nonempty
      (fun w : InfFiber K E v =>
        extendZeroSum (archToricLog (K := K) (E := E) t v) w) =
      univ.sup' univ_nonempty
        (fun w : InfFiber K E v => Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖) -
      (1 / (Fintype.card (InfFiber K E v) : ℝ)) *
        ∑ w' : InfFiber K E v, Real.log ‖(t (.inf w'.1) : (Place.inf w'.1).Completion)‖ := by
    simp_rw [extendZeroSum_archToricLog]
    set c := (1 / (Fintype.card (InfFiber K E v) : ℝ)) *
      ∑ w' : InfFiber K E v, Real.log ‖(t (.inf w'.1) : (Place.inf w'.1).Completion)‖
    apply le_antisymm
    · refine sup'_le univ_nonempty _ fun w _ => sub_le_sub_right
        (le_sup' (fun u : InfFiber K E v =>
          Real.log ‖(t (.inf u.1) : (Place.inf u.1).Completion)‖) (mem_univ w)) c
    · rw [sub_le_iff_le_add]
      refine sup'_le univ_nonempty _ fun w _ => ?_
      have hle := le_sup'
        (fun u : InfFiber K E v =>
          Real.log ‖(t (.inf u.1) : (Place.inf u.1).Completion)‖ - c) (mem_univ w)
      linarith
  rw [hsup_eq, hden_eq, hsup_shift]
  have hcard_deg : (Module.finrank K E * (Place.inf v).deg : ℝ) *
      (1 / (Fintype.card (InfFiber K E v) : ℝ)) =
      ((Place.inf (archBasepoint K E v).1).deg : ℝ) := by
    have hmul : (Fintype.card (InfFiber K E v) : ℝ) *
        ((Place.inf (archBasepoint K E v).1).deg : ℝ) =
        (Module.finrank K E * (Place.inf v).deg : ℝ) := by
      exact_mod_cast card_infFiber_mul_deg (K := K) (E := E) v
    set N : ℝ := (Fintype.card (InfFiber K E v) : ℝ)
    have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← hmul, mul_comm N _, mul_assoc, one_div, mul_inv_cancel₀ hN, mul_one]
  push_cast at hcard_deg ⊢
  calc
    (Module.finrank K E : ℝ) * ((Place.inf v).deg : ℝ) *
        univ.sup' univ_nonempty
          (fun w : InfFiber K E v => Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖) -
      ((Place.inf (archBasepoint K E v).1).deg : ℝ) *
        ∑ w : InfFiber K E v, Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖
    _ = ((Module.finrank K E : ℝ) * ((Place.inf v).deg : ℝ)) *
          univ.sup' univ_nonempty
            (fun w : InfFiber K E v => Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖) -
        (((Module.finrank K E : ℝ) * ((Place.inf v).deg : ℝ)) *
          (1 / (Fintype.card (InfFiber K E v) : ℝ))) *
          ∑ w : InfFiber K E v, Real.log ‖(t (.inf w.1) : (Place.inf w.1).Completion)‖ := by
      rw [hcard_deg]
    _ = _ := by ring

/-- Continuous homomorphic section `ArchToricSpace K E → Idele E` supported strictly at
archimedean places with positive real coordinates and trivial global module character. -/
def archSingleLift (x : ArchToricSpace K E) : Idele E :=
  ⟨fun p =>
    match p with
    | .inf w =>
      let v := w.comap (algebraMap K E)
      let r := extendZeroSum (x v) ⟨w, rfl⟩
      Units.map (algebraMap ℝ (Place.inf w).Completion).toMonoidHom
        (Units.mk0 (Real.exp r) (Real.exp_ne_zero r))
    | .fin _ => 1,
    Filter.Eventually.of_forall fun p => by
      cases p with
      | inf w => simp
      | fin w => exact (Place.fin w).subgroup.one_mem⟩

@[simp]
lemma archSingleLift_fin (x : ArchToricSpace K E) (w : FinPlace E) :
    archSingleLift x (.fin w) = 1 := rfl

lemma norm_archSingleLift_inf (x : ArchToricSpace K E) (w : InfinitePlace E) :
    ‖(archSingleLift x (.inf w) : (Place.inf w).Completion)‖ =
      Real.exp (extendZeroSum (x (w.comap (algebraMap K E))) ⟨w, rfl⟩) := by
  change ‖algebraMap ℝ (Place.inf w).Completion (Real.exp _)‖ = _
  rw [norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le]

@[simp]
lemma archToricLog_archSingleLift (x : ArchToricSpace K E) :
    archToricLog (K := K) (E := E) (archSingleLift x) = x := by
  ext v u
  dsimp only [archToricLog]
  have hlog (w : InfFiber K E v) :
      Real.log ‖(archSingleLift x (.inf w.1) : (Place.inf w.1).Completion)‖ =
        extendZeroSum (x v) w := by
    rw [norm_archSingleLift_inf, Real.log_exp]
    cases w with | mk w₀ hw₀ => subst hw₀; rfl
  rw [hlog u.1]
  have hsum : (∑ w : InfFiber K E v,
      Real.log ‖(archSingleLift x (.inf w.1) : (Place.inf w.1).Completion)‖) = 0 := by
    simp_rw [hlog]
    exact sum_extendZeroSum (x v)
  rw [hsum, mul_zero, sub_zero, extendZeroSum_ne (x v) u.2]

end ArchimedeanToricSpace

section DiscreteAndGlobalToricQuotient

attribute [local instance] Place.Above.algebra Place.Above.finite

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E] [Fintype ι]

/-- Product of local unit groups `∏_{w ∣ v} E_wˣ` above a finite place `v : FinPlace K`. -/
abbrev LocalFinProd (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinPlace K) : Type _ :=
  (w : Place.Above (algebraMap K E) (.fin v)) → w.1.Completionˣ

/-- Diagonal local base scaling `K_vˣ →* ∏_{w ∣ v} E_wˣ`. -/
def localScaleHom (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinPlace K) :
    (Place.fin v).Completionˣ →* LocalFinProd K E v where
  toFun c w := Place.mapUnits w.2 c
  map_one' := by ext w; simp
  map_mul' a b := by ext w; simp [map_mul]

/-- Subgroup of `∏_{w ∣ v} E_wˣ` coming from `K_vˣ`. -/
def localScaleSubgroup (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinPlace K) : Subgroup (LocalFinProd K E v) :=
  (localScaleHom K E v).range

/-- Left-multiplication invariance subgroup `{g | ∀ x, f (g * x) = f x}` of a function on a group. -/
def leftInvarianceSubgroup {G α : Type*} [Group G] (f : G → α) : Subgroup G where
  carrier := {g | ∀ x, f (g * x) = f x}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by rw [mul_assoc, ha, hb]
  inv_mem' {a} ha x := by
    have h := ha (a⁻¹ * x)
    rw [mul_inv_cancel_left] at h
    exact h.symm

/-- Compact open local level subgroup at `v : FinPlace K` preserving both `localToricHeightLocal`
and (when `Place.fin v ∉ S`) `localWeilHeightLocal`. -/
def localCompactLevel (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) : Subgroup (LocalFinProd K E v) where
  carrier := {tv |
    (∀ w : Place.Above (algebraMap K E) (.fin v), tv w ∈ w.1.subgroup) ∧
    (Place.fin v ∉ S → localWeilHeightLocal ω v tv = 1)}
  one_mem' := by
    refine ⟨fun w => w.1.subgroup.one_mem, fun hv => ?_⟩
    have hgood : IsGoodBasisPlace ω v := by
      by_contra hbad
      exact hv (hS ((fin_mem_badBasisPlaces_iff ω v).mpr ((mem_badBasisFinPlaces ω v).mpr hbad)))
    exact localWeilHeightLocal_one ω v hgood
  mul_mem' {a b} ha hb := by
    refine ⟨fun w => w.1.subgroup.mul_mem (ha.1 w) (hb.1 w), fun hv => ?_⟩
    have hgood : IsGoodBasisPlace ω v := by
      by_contra hbad
      exact hv (hS ((fin_mem_badBasisPlaces_iff ω v).mpr ((mem_badBasisFinPlaces ω v).mpr hbad)))
    change localWeilHeightLocal ω v (fun w => a w * b w) = 1
    rw [localWeilHeightLocal_mul_of_eq_one ω v hgood (ha.2 hv)]
    exact hb.2 hv
  inv_mem' {a} ha := by
    refine ⟨fun w => w.1.subgroup.inv_mem (ha.1 w), fun hv => ?_⟩
    have hgood : IsGoodBasisPlace ω v := by
      by_contra hbad
      exact hv (hS ((fin_mem_badBasisPlaces_iff ω v).mpr ((mem_badBasisFinPlaces ω v).mpr hbad)))
    exact localWeilHeightLocal_inv_eq_one ω v hgood (ha.2 hv)

lemma isOpen_localCompactLevel (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    IsOpen (localCompactLevel ω S hS v : Set (LocalFinProd K E v)) := by
  have h1 : IsOpen {tv : LocalFinProd K E v |
      ∀ w : Place.Above (algebraMap K E) (.fin v), tv w ∈ w.1.subgroup} := by
    have heq1 : {tv : LocalFinProd K E v |
        ∀ w : Place.Above (algebraMap K E) (.fin v), tv w ∈ w.1.subgroup} =
        ⋂ w : Place.Above (algebraMap K E) (.fin v),
          (fun p : LocalFinProd K E v => p w) ⁻¹' (w.1.subgroup : Set w.1.Completionˣ) := by
      ext tv; simp
    rw [heq1]
    exact isOpen_iInter_of_finite fun w : Place.Above (algebraMap K E) (.fin v) =>
      w.1.isOpen_subgroup.preimage (continuous_apply w)
  have h2 : IsOpen {tv : LocalFinProd K E v |
      Place.fin v ∉ S → localWeilHeightLocal ω v tv = 1} := by
    by_cases hv : Place.fin v ∈ S
    · have heq : {tv : LocalFinProd K E v |
          Place.fin v ∉ S → localWeilHeightLocal ω v tv = 1} = Set.univ :=
        Set.eq_univ_of_forall fun _ hnot => (hnot hv).elim
      rw [heq]
      exact isOpen_univ
    · have hgood : IsGoodBasisPlace ω v := by
        by_contra hbad
        exact hv (hS ((fin_mem_badBasisPlaces_iff ω v).mpr
          ((mem_badBasisFinPlaces ω v).mpr hbad)))
      have heq : {tv : LocalFinProd K E v |
          Place.fin v ∉ S → localWeilHeightLocal ω v tv = 1} =
          {tv : LocalFinProd K E v | localWeilHeightLocal ω v tv = 1} := by
        ext tv; simp [hv]
      rw [heq]
      exact isOpen_weilLevelSet ω v hgood
  exact h1.inter h2

/-- Open local toric kernel `K_vˣ · U_{ω, S, v} ≤ ∏_{w ∣ v} E_wˣ`. -/
def localToricKer (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) : Subgroup (LocalFinProd K E v) :=
  localScaleSubgroup K E v ⊔ localCompactLevel ω S hS v

instance normal_localToricKer (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    (localToricKer ω S hS v).Normal :=
  Subgroup.normal_of_isMulCommutative _

lemma isOpen_localToricKer (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    IsOpen (localToricKer ω S hS v : Set (LocalFinProd K E v)) := by
  let U := localCompactLevel ω S hS v
  let H := localToricKer ω S hS v
  have hUH : U ≤ H := le_sup_right
  have hU_open : IsOpen (U : Set (LocalFinProd K E v)) := isOpen_localCompactLevel ω S hS v
  have hcov : (H : Set (LocalFinProd K E v)) =
      ⋃ h : H, (fun x : LocalFinProd K E v => (h : LocalFinProd K E v) * x) '' (U : Set _) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, 1, U.one_mem, mul_one x⟩
    · rintro ⟨⟨h, hh⟩, u, hu, rfl⟩
      exact H.mul_mem hh (hUH hu)
  rw [hcov]
  exact isOpen_iUnion fun h => (Homeomorph.mulLeft (h : LocalFinProd K E v)).isOpenMap _ hU_open

lemma localToricKer_le_toricHeightInvariance (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    localToricKer ω S hS v ≤ leftInvarianceSubgroup (localToricHeightLocal K E (.fin v)) := by
  refine sup_le ?_ ?_
  · rintro _ ⟨c, rfl⟩ uv
    change localToricHeightLocal K E (.fin v) (fun w => Place.mapUnits w.2 c * uv w) =
      localToricHeightLocal K E (.fin v) uv
    exact localToricHeightLocal_scale (.fin v) c uv
  · intro tv htv uv
    change localToricHeightLocal K E (.fin v) (fun w => tv w * uv w) =
      localToricHeightLocal K E (.fin v) uv
    refine localToricHeightLocal_mul_of_norm_eq_one (.fin v) (fun w => ?_) uv
    exact (w.1.mem_subgroup (tv w)).mp (htv.1 w) fun hinf =>
      Place.not_isInf_fin v (by rwa [← w.2, Place.isInf_comap])

/-- Local Campana factor `(∏_{w ∣ v} E_wˣ) → ℝ` at a finite place `v : FinPlace K`. -/
def localCampanaFactorLocal (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (v : FinPlace K) (tv : LocalFinProd K E v) : ℝ :=
  if Place.fin v ∈ S then 1
  else
    let h := localWeilHeightLocal ω v tv
    if h = 1 ∨ (v.asIdeal.absNorm : ℝ) ^ m ≤ h then 1 else 0

lemma localToricKer_le_campanaInvariance (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    localToricKer ω S hS v ≤ leftInvarianceSubgroup (localCampanaFactorLocal ω m S v) := by
  refine sup_le ?_ ?_
  · rintro _ ⟨c, rfl⟩ uv
    change localCampanaFactorLocal ω m S v (localScaleHom K E v c * uv) =
      localCampanaFactorLocal ω m S v uv
    unfold localCampanaFactorLocal
    split_ifs with hv
    · rfl
    · have hsc : localWeilHeightLocal ω v (localScaleHom K E v c * uv) =
          localWeilHeightLocal ω v uv :=
        localWeilHeightLocal_scale ω v c uv
      simp only [hsc]
  · intro tv htv uv
    change localCampanaFactorLocal ω m S v (tv * uv) = localCampanaFactorLocal ω m S v uv
    unfold localCampanaFactorLocal
    by_cases hv : Place.fin v ∈ S
    · simp [hv]
    · have hgood : IsGoodBasisPlace ω v := by
        by_contra hbad
        exact hv (hS ((fin_mem_badBasisPlaces_iff ω v).mpr
          ((mem_badBasisFinPlaces ω v).mpr hbad)))
      have hmul : localWeilHeightLocal ω v (tv * uv) = localWeilHeightLocal ω v uv :=
        localWeilHeightLocal_mul_of_eq_one ω v hgood (htv.2 hv) uv
      simp only [hv, ↓reduceIte, hmul]

/-- Local discrete additive quotient group `Q_v = (∏_{w ∣ v} E_wˣ) / (K_vˣ · U_{ω, S, v})`. -/
abbrev LocalDiscQuot (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) : Type _ :=
  Additive (LocalFinProd K E v ⧸ localToricKer ω S hS v)

/-- Local Batyrev–Tschinkel height descended to `LocalDiscQuot ω S hS v`. -/
def localDiscToricHeight (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) (q : LocalDiscQuot ω S hS v) : ℝ :=
  Quotient.liftOn' (Additive.toMul q) (localToricHeightLocal K E (.fin v)) fun a b hab => by
    have hmem : a⁻¹ * b ∈ localToricKer ω S hS v := QuotientGroup.leftRel_apply.mp hab
    have hinv : localToricHeightLocal K E (.fin v) ((a⁻¹ * b) * a) =
        localToricHeightLocal K E (.fin v) a :=
      localToricKer_le_toricHeightInvariance ω S hS v hmem a
    have hba : (a⁻¹ * b) * a = b := by
      ext w
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [mul_comm _ (a w), mul_inv_cancel_left]
    rw [hba] at hinv
    exact hinv.symm

@[simp]
lemma localDiscToricHeight_zero (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    localDiscToricHeight ω S hS v 0 = 1 :=
  localToricHeightLocal_eq_one_of_norm_eq_one (.fin v) fun _ => by simp

lemma one_le_localDiscToricHeight (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) (q : LocalDiscQuot ω S hS v) :
    1 ≤ localDiscToricHeight ω S hS v q := by
  obtain ⟨tv, htv⟩ := Quotient.exists_rep (Additive.toMul q)
  change 1 ≤ Quotient.liftOn' (Additive.toMul q) _ _
  rw [← htv]
  exact one_le_localToricHeightLocal (.fin v) tv

/-- Local weak Campana indicator descended to `LocalDiscQuot ω S hS v`. -/
def localDiscCampanaFactor (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) (q : LocalDiscQuot ω S hS v) : ℝ :=
  Quotient.liftOn' (Additive.toMul q) (localCampanaFactorLocal ω m S v) fun a b hab => by
    have hmem : a⁻¹ * b ∈ localToricKer ω S hS v := QuotientGroup.leftRel_apply.mp hab
    have hinv : localCampanaFactorLocal ω m S v ((a⁻¹ * b) * a) =
        localCampanaFactorLocal ω m S v a :=
      localToricKer_le_campanaInvariance ω m S hS v hmem a
    have hba : (a⁻¹ * b) * a = b := by
      ext w
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [mul_comm _ (a w), mul_inv_cancel_left]
    rw [hba] at hinv
    exact hinv.symm

@[simp]
lemma localDiscCampanaFactor_zero (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    localDiscCampanaFactor ω m S hS v 0 = 1 := by
  change localCampanaFactorLocal ω m S v 1 = 1
  unfold localCampanaFactorLocal
  split_ifs with hv
  · rfl
  · have hgood : IsGoodBasisPlace ω v := by
      by_contra hbad
      exact hv (hS ((fin_mem_badBasisPlaces_iff ω v).mpr ((mem_badBasisFinPlaces ω v).mpr hbad)))
    simp [localWeilHeightLocal_one ω v hgood]

/-- Local projection `Idele E → LocalDiscQuot ω S hS v`. -/
def ideleLocalDiscProj (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) (t : Idele E) :
    LocalDiscQuot ω S hS v :=
  Additive.ofMul (QuotientGroup.mk (s := localToricKer ω S hS v) (fun w => t w.1))

lemma eventually_ideleLocalDiscProj_eq_zero (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (t : Idele E) :
    ∀ᶠ v : FinPlace K in cofinite, ideleLocalDiscProj ω S hS v t = 0 := by
  have hnorm : ∀ᶠ v : FinPlace K in cofinite,
      ∀ w : Place.Above (algebraMap K E) (.fin v), t w.1 ∈ w.1.subgroup := by
    have hev := Place.eventually_above (algebraMap K E) t.eventually_norm_eq
    rw [Place.eventually_iff_fin] at hev
    filter_upwards [hev] with v hv w
    exact (w.1.mem_subgroup (t w.1)).mpr fun _ => hv w
  have hfin_inj : Function.Injective (Place.fin (K := K)) := fun _ _ h => Place.fin.inj h
  have hnotS : ∀ᶠ v : FinPlace K in cofinite, Place.fin v ∉ S := by
    refine eventually_cofinite.mpr ((hS_fin.preimage hfin_inj.injOn).subset fun v hv => ?_)
    change ¬ Place.fin v ∉ S at hv
    exact not_not.mp hv
  filter_upwards [hnorm, hnotS, eventually_localWeilHeightLocal_eq_toric ω] with v hv1 hvS hv2
  unfold ideleLocalDiscProj
  apply Additive.toMul.injective
  change QuotientGroup.mk (s := localToricKer ω S hS v) (fun w => t w.1) = 1
  rw [QuotientGroup.eq_one_iff]
  have hmem : (fun w : Place.Above (algebraMap K E) (.fin v) => t w.1) ∈
      localCompactLevel ω S hS v := by
    refine ⟨hv1, fun _ => ?_⟩
    rw [hv2]
    refine localToricHeightLocal_eq_one_of_norm_eq_one (.fin v) fun w => ?_
    exact (w.1.mem_subgroup (t w.1)).mp (hv1 w) fun hinf =>
      Place.not_isInf_fin v (by rwa [← w.2, Place.isInf_comap])
  exact (le_sup_right : localCompactLevel ω S hS v ≤ localToricKer ω S hS v) hmem

/-- Global discrete finite-place toric group `D_T = ⨁_{v : FinPlace K} LocalDiscQuot ω S hS v`. -/
abbrev DiscToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) : Type _ :=
  Π₀ v : FinPlace K, LocalDiscQuot ω S hS v

instance instAddCommGroupDiscToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) : AddCommGroup (DiscToricSpace ω S hS) :=
  { (inferInstance : AddGroup (DiscToricSpace ω S hS)) with
    add_comm := fun a b => by ext v; exact add_comm (a v) (b v) }

instance instTopologicalSpaceDiscToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) : TopologicalSpace (DiscToricSpace ω S hS) := ⊥

instance instDiscreteTopologyDiscToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) : DiscreteTopology (DiscToricSpace ω S hS) := ⟨rfl⟩

instance instIsTopologicalAddGroupDiscToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) : IsTopologicalAddGroup (DiscToricSpace ω S hS) := by
  have : DiscreteTopology (DiscToricSpace ω S hS × DiscToricSpace ω S hS) := inferInstance
  exact { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }

/-- Finite-place projection `Idele E → DiscToricSpace ω S hS`. -/
def discToricProj (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (t : Idele E) :
    DiscToricSpace ω S hS :=
  DFinsupp.mk (eventually_cofinite.mp (eventually_ideleLocalDiscProj_eq_zero ω S hS hS_fin t)).toFinset
    fun v => ideleLocalDiscProj ω S hS v.1 t

@[simp]
lemma discToricProj_apply (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (t : Idele E) (v : FinPlace K) :
    discToricProj ω S hS hS_fin t v = ideleLocalDiscProj ω S hS v t := by
  unfold discToricProj
  rw [DFinsupp.mk_apply]
  split_ifs with hv
  · rfl
  · have hnot : ¬ ideleLocalDiscProj ω S hS v t ≠ 0 := by
      simpa [Set.Finite.mem_toFinset] using hv
    exact (not_not.mp hnot).symm

@[simp]
lemma discToricProj_one (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    discToricProj ω S hS hS_fin 1 = 0 := by
  ext v
  rw [discToricProj_apply, DFinsupp.zero_apply]
  apply Additive.toMul.injective
  change QuotientGroup.mk (s := localToricKer ω S hS v) 1 = 1
  simp

lemma discToricProj_mul (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (s t : Idele E) :
    discToricProj ω S hS hS_fin (s * t) =
      discToricProj ω S hS hS_fin s + discToricProj ω S hS hS_fin t := by
  ext v
  simp only [discToricProj_apply, DFinsupp.add_apply]
  unfold ideleLocalDiscProj
  rw [← ofMul_mul, ← QuotientGroup.mk_mul]
  rfl

lemma discToricProj_map_base (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (c : Idele K) :
    discToricProj ω S hS hS_fin (Idele.map (algebraMap K E) c) = 0 := by
  ext v
  rw [discToricProj_apply, DFinsupp.zero_apply]
  apply Additive.toMul.injective
  change QuotientGroup.mk (s := localToricKer ω S hS v) _ = 1
  rw [QuotientGroup.eq_one_iff]
  have hmem : (fun w : Place.Above (algebraMap K E) (.fin v) =>
      Idele.map (algebraMap K E) c w.1) ∈ localScaleSubgroup K E v := by
    refine ⟨c (.fin v), ?_⟩
    ext w
    simp [localScaleHom, Idele.map_apply_of w.2]
  exact (le_sup_left : localScaleSubgroup K E v ≤ localToricKer ω S hS v) hmem

@[simp]
lemma discToricProj_archSingleLift (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (x : ArchToricSpace K E) :
    discToricProj ω S hS hS_fin (archSingleLift x) = 0 := by
  ext v
  rw [discToricProj_apply, DFinsupp.zero_apply]
  apply Additive.toMul.injective
  have hone : (fun w : Place.Above (algebraMap K E) (.fin v) => archSingleLift x w.1) = 1 := by
    ext ⟨p, hp⟩
    rcases p with u | w₀
    · exact (Place.not_isInf_fin v (hp ▸ (Place.isInf_comap (algebraMap K E) (.inf u)).mpr
        (Place.isInf_inf u))).elim
    · simp
  change QuotientGroup.mk (s := localToricKer ω S hS v)
    (fun w : Place.Above (algebraMap K E) (.fin v) => archSingleLift x w.1) = 1
  rw [hone]
  simp

lemma continuous_discToricProj (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    Continuous (discToricProj ω S hS hS_fin) := by
  rw [continuous_def]
  intro U _
  rw [isOpen_iff_forall_mem_open]
  intro t ht
  have hfin_inj : Function.Injective (Place.fin (K := K)) := fun _ _ h => Place.fin.inj h
  have hex : ∃ F : Finset (FinPlace K), ∀ v : FinPlace K, v ∉ F →
      Place.fin v ∉ S ∧
      ∀ tv : LocalFinProd K E v,
        localWeilHeightLocal ω v tv = localToricHeightLocal K E (.fin v) tv := by
    have hnotS : ∀ᶠ v : FinPlace K in cofinite, Place.fin v ∉ S :=
      eventually_cofinite.mpr ((hS_fin.preimage hfin_inj.injOn).subset fun v hv => by
        change ¬ Place.fin v ∉ S at hv
        exact not_not.mp hv)
    have hboth := hnotS.and (eventually_localWeilHeightLocal_eq_toric ω)
    exact ⟨(eventually_cofinite.mp hboth).toFinset, fun v hv => by
      by_contra hnot
      exact hv ((Set.Finite.mem_toFinset _).mpr hnot)⟩
  obtain ⟨F, hF⟩ := hex
  let W_fin : Set (Idele E) :=
    ⋂ v ∈ F, (fun u : Idele E => (fun w : Place.Above (algebraMap K E) (.fin v) => u w.1)) ⁻¹'
      (localToricKer ω S hS v : Set (LocalFinProd K E v))
  have hW_fin_open : IsOpen W_fin := by
    refine isOpen_biInter_finset fun v _ => (isOpen_localToricKer ω S hS v).preimage ?_
    exact continuous_pi fun w => Idele.continuous_eval w.1
  let W : Set (Idele E) := (Idele.level (K := E) ∅ : Set (Idele E)) ∩ W_fin
  have hW_open : IsOpen W := (Idele.isOpen_level ∅).inter hW_fin_open
  have h1_mem : (1 : Idele E) ∈ W :=
    ⟨(Idele.level ∅).one_mem, Set.mem_iInter₂.mpr fun v _ => (localToricKer ω S hS v).one_mem⟩
  have hW_ker : ∀ u ∈ W, discToricProj ω S hS hS_fin u = 0 := by
    intro u ⟨hu_lvl, hu_fin⟩
    ext v
    rw [discToricProj_apply, DFinsupp.zero_apply]
    apply Additive.toMul.injective
    change QuotientGroup.mk (s := localToricKer ω S hS v) _ = 1
    rw [QuotientGroup.eq_one_iff]
    by_cases hvF : v ∈ F
    · exact Set.mem_iInter₂.mp hu_fin v hvF
    · have hmem : (fun w : Place.Above (algebraMap K E) (.fin v) => u w.1) ∈
          localCompactLevel ω S hS v := by
        refine ⟨fun w => ?_, fun _ => ?_⟩
        · rcases w with ⟨u_inf | w₀, hw⟩
          · exact (Place.not_isInf_fin v (hw ▸ (Place.isInf_comap (algebraMap K E)
              (.inf u_inf)).mpr (Place.isInf_inf u_inf))).elim
          · exact Idele.mem_level.mp hu_lvl (.fin w₀) (by simp)
        · rw [(hF v hvF).2]
          refine localToricHeightLocal_eq_one_of_norm_eq_one (.fin v) fun w => ?_
          rcases w with ⟨u_inf | w₀, hw⟩
          · exact (Place.not_isInf_fin v (hw ▸ (Place.isInf_comap (algebraMap K E)
              (.inf u_inf)).mpr (Place.isInf_inf u_inf))).elim
          · exact ((Place.fin w₀).mem_subgroup _).mp
              (Idele.mem_level.mp hu_lvl (.fin w₀) (by simp)) (Place.not_isInf_fin w₀)
      exact (le_sup_right : localCompactLevel ω S hS v ≤ localToricKer ω S hS v) hmem
  refine ⟨(fun x => t * x) '' W, ?_,
    (Homeomorph.mulLeft t).isOpenMap W hW_open, ⟨1, h1_mem, mul_one t⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  change discToricProj ω S hS hS_fin (t * u) ∈ U
  rw [discToricProj_mul, hW_ker u hu, add_zero]
  exact ht

/-- Locally compact abelian toric quotient `G_T = V_T × D_T`. -/
abbrev ToricGroup (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) : Type _ :=
  ArchToricSpace K E × DiscToricSpace ω S hS

/-- Continuous projection `Idele E → ToricGroup ω S hS`. -/
def ideleToToric (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (t : Idele E) :
    ToricGroup ω S hS :=
  (archToricLog (K := K) (E := E) t, discToricProj ω S hS hS_fin t)

@[simp]
lemma ideleToToric_one (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ideleToToric ω S hS hS_fin 1 = 0 :=
  Prod.ext archToricLog_one (discToricProj_one ω S hS hS_fin)

lemma ideleToToric_mul (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (s t : Idele E) :
    ideleToToric ω S hS hS_fin (s * t) =
      ideleToToric ω S hS hS_fin s + ideleToToric ω S hS hS_fin t :=
  Prod.ext (archToricLog_mul s t) (discToricProj_mul ω S hS hS_fin s t)

lemma continuous_ideleToToric (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    Continuous (ideleToToric ω S hS hS_fin) :=
  continuous_archToricLog.prodMk (continuous_discToricProj ω S hS hS_fin)

lemma ideleToToric_map_base (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (c : Idele K) :
    ideleToToric ω S hS hS_fin (Idele.map (algebraMap K E) c) = 0 :=
  Prod.ext (archToricLog_map_base c) (discToricProj_map_base ω S hS hS_fin c)

/-- Batyrev–Tschinkel anticanonical height on `ToricGroup ω S hS`. -/
def toricGroupHeight (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (x : ToricGroup ω S hS) : ℝ :=
  (∏ v : InfinitePlace K, archToricHeightFiber v (x.1 v)) *
    ∏ v ∈ x.2.support, localDiscToricHeight ω S hS v (x.2 v)

@[simp]
lemma toricGroupHeight_zero (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) :
    toricGroupHeight ω S hS 0 = 1 := by
  unfold toricGroupHeight archToricHeightFiber
  simp [extendZeroSum]

private lemma one_le_prod_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a t))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma one_le_toricGroupHeight (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (x : ToricGroup ω S hS) :
    1 ≤ toricGroupHeight ω S hS x :=
  one_le_mul_of_one_le_of_one_le
    (one_le_prod_real univ _ fun v _ => one_le_archToricHeightFiber v (x.1 v))
    (one_le_prod_real x.2.support _ fun v _ => one_le_localDiscToricHeight ω S hS v (x.2 v))

lemma continuous_toricGroupHeight (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) :
    Continuous (toricGroupHeight ω S hS) := by
  unfold toricGroupHeight
  refine Continuous.mul ?_ ?_
  · exact continuous_finsetProd univ fun v _ =>
      (continuous_archToricHeightFiber v).comp ((continuous_apply v).comp continuous_fst)
  · have hdisc : Continuous (fun d : DiscToricSpace ω S hS =>
        ∏ v ∈ d.support, localDiscToricHeight ω S hS v (d v)) :=
      continuous_of_discreteTopology
    exact hdisc.comp continuous_snd

lemma globalToricHeight_eq_toricGroupHeight (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (t : Idele E) :
    globalToricHeight K E t = toricGroupHeight ω S hS (ideleToToric ω S hS hS_fin t) := by
  unfold globalToricHeight toricGroupHeight ideleToToric
  dsimp only
  let F_inf : Finset (Place K) := univ.image Place.inf
  let F_fin : Finset (Place K) := (discToricProj ω S hS hS_fin t).support.image Place.fin
  have hdisj : Disjoint F_inf F_fin := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨v₂, -, heq⟩ := Finset.mem_image.mp hp₂
    exact Place.not_isInf_fin v₂ (heq ▸ Place.isInf_inf v₁)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := F_inf ∪ F_fin)]
  · rw [Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_image (fun _ _ _ _ h => Place.inf.inj h)]
      exact Finset.prod_congr rfl fun v _ => localToricHeight_inf_eq_archToricHeightFiber v t
    · rw [Finset.prod_image (fun _ _ _ _ h => Place.fin.inj h)]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [discToricProj_apply]
      rfl
  · intro p hp
    rcases p with v_inf | v_fin
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem Place.inf (mem_univ v_inf)))
    · refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v_fin, ?_, rfl⟩))
      rw [DFinsupp.mem_support_toFun, discToricProj_apply]
      intro h0
      apply hp
      dsimp only
      have h1 : localDiscToricHeight ω S hS v_fin (ideleLocalDiscProj ω S hS v_fin t) =
          localToricHeight K E (.fin v_fin) t := rfl
      rw [← h1, h0, localDiscToricHeight_zero]

/-- Weak Campana indicator descended to `ToricGroup ω S hS`. -/
def toricGroupCampanaIndicator (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (x : ToricGroup ω S hS) : ℝ :=
  ∏ v ∈ x.2.support, localDiscCampanaFactor ω m S hS v (x.2 v)

lemma continuous_toricGroupCampanaIndicator (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) :
    Continuous (toricGroupCampanaIndicator ω m S hS) := by
  have hdisc : Continuous (fun d : DiscToricSpace ω S hS =>
      ∏ v ∈ d.support, localDiscCampanaFactor ω m S hS v (d v)) :=
    continuous_of_discreteTopology
  exact hdisc.comp continuous_snd

lemma globalCampanaIndicator_eq_toricGroup (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (t : Idele E) :
    globalCampanaIndicator ω m S t =
      toricGroupCampanaIndicator ω m S hS (ideleToToric ω S hS hS_fin t) := by
  unfold globalCampanaIndicator toricGroupCampanaIndicator ideleToToric
  dsimp only
  let F_fin : Finset (Place K) := (discToricProj ω S hS hS_fin t).support.image Place.fin
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := F_fin)]
  · rw [Finset.prod_image (fun _ _ _ _ h => Place.fin.inj h)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [discToricProj_apply]
    rfl
  · intro p hp
    rcases p with v_inf | v_fin
    · exfalso
      apply hp
      dsimp only [localCampanaIndicator]
      split_ifs <;> rfl
    · refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v_fin, ?_, rfl⟩)
      rw [DFinsupp.mem_support_toFun, discToricProj_apply]
      intro h0
      apply hp
      dsimp only
      have h1 : localDiscCampanaFactor ω m S hS v_fin (ideleLocalDiscProj ω S hS v_fin t) =
          localCampanaIndicator ω m S (.fin v_fin) t := rfl
      rw [← h1, h0, localDiscCampanaFactor_zero]

/-- Group homomorphism `T(K) = TorusPoint K E →* Multiplicative (ToricGroup ω S hS)`. -/
def torusToToricHom (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    TorusPoint K E →* Multiplicative (ToricGroup ω S hS) :=
  QuotientGroup.lift (baseUnitsSubgroup K E)
    { toFun := fun α => Multiplicative.ofAdd (ideleToToric ω S hS hS_fin (Idele.diag α))
      map_one' := by simp
      map_mul' := fun α β => by simp [map_mul, ideleToToric_mul] }
    (by
      rintro _ ⟨c, rfl⟩
      change Multiplicative.ofAdd
        (ideleToToric ω S hS hS_fin (Idele.diag (Units.map (algebraMap K E).toMonoidHom c))) = 1
      rw [← Idele.map_diag, ideleToToric_map_base]
      rfl)

lemma toricHeight_eq_toricGroupHeight (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (P : TorusPoint K E) :
    toricHeight P =
      toricGroupHeight ω S hS (Multiplicative.toAdd (torusToToricHom ω S hS hS_fin P)) := by
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective P
  rw [toricHeight_mk, globalToricHeight_eq_toricGroupHeight ω S hS hS_fin]
  rfl

/-- Finiteness of `ker(torusToToricHom)` (controlling roots of unity modulo `Kˣ`). -/
lemma finite_ker_torusToToricHom (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ((torusToToricHom ω S hS hS_fin).ker : Set (TorusPoint K E)).Finite := by
  refine (finite_toricHeight_le (K := K) (E := E) 1).subset fun P hP => ?_
  change toricHeight P ≤ 1
  rw [toricHeight_eq_toricGroupHeight ω S hS hS_fin P]
  have h0 : Multiplicative.toAdd (torusToToricHom ω S hS hS_fin P) = 0 := by
    change Multiplicative.toAdd (torusToToricHom ω S hS hS_fin P) = Multiplicative.toAdd 1
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hP)
  rw [h0, toricGroupHeight_zero]

/-- Rational toric lattice `Γ_T ≤ ToricGroup ω S hS`, image of `T(K)` in `G_T`. -/
def toricLattice (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) : AddSubgroup (ToricGroup ω S hS) :=
  Subgroup.toAddSubgroup (torusToToricHom ω S hS hS_fin).range



lemma mem_toricLattice_iff (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (x : ToricGroup ω S hS) :
    x ∈ toricLattice ω S hS hS_fin ↔
      ∃ P : TorusPoint K E, Multiplicative.toAdd (torusToToricHom ω S hS hS_fin P) = x := by
  change Multiplicative.ofAdd x ∈ (torusToToricHom ω S hS hS_fin).range ↔ _
  simp only [MonoidHom.mem_range]
  exact ⟨fun ⟨P, hP⟩ => ⟨P, congrArg Multiplicative.toAdd hP⟩,
    fun ⟨P, hP⟩ => ⟨P, Multiplicative.toAdd.injective hP⟩⟩

/-- Discreteness of `toricLattice ω S hS hS_fin` inside `ToricGroup ω S hS`, proved directly
from Northcott finiteness `finite_toricHeight_le`. -/
instance discreteTopology_toricLattice (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    DiscreteTopology (toricLattice ω S hS hS_fin) := by
  apply discreteTopology_of_isOpen_singleton_zero
  let U : Set (ToricGroup ω S hS) := {x | toricGroupHeight ω S hS x < 2}
  have hU_open : IsOpen U := isOpen_Iio.preimage (continuous_toricGroupHeight ω S hS)
  let V : Set (toricLattice ω S hS hS_fin) := Subtype.val ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage continuous_subtype_val
  have hV_fin : V.Finite := by
    let img := (fun P : TorusPoint K E =>
      Multiplicative.toAdd (torusToToricHom ω S hS hS_fin P)) ''
      {P : TorusPoint K E | toricHeight P ≤ 2}
    have himg_fin : img.Finite := (finite_toricHeight_le (K := K) (E := E) 2).image _
    refine (himg_fin.preimage Subtype.val_injective.injOn).subset fun γ hγ => ?_
    obtain ⟨P, hP⟩ := (mem_toricLattice_iff ω S hS hS_fin γ.1).mp γ.2
    refine ⟨P, ?_, hP⟩
    change toricHeight P ≤ 2
    rw [toricHeight_eq_toricGroupHeight ω S hS hS_fin P, hP]
    exact le_of_lt hγ
  have h0_mem : (0 : toricLattice ω S hS hS_fin) ∈ V := by
    change toricGroupHeight ω S hS 0 < 2
    rw [toricGroupHeight_zero]
    norm_num
  have hdiff_closed : IsClosed (V \ {0}) := (hV_fin.sdiff).isClosed
  have heq : ({0} : Set (toricLattice ω S hS hS_fin)) = V ∩ (V \ {0})ᶜ := by
    ext γ
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff,
      not_and, not_not]
    exact ⟨fun h => by subst h; exact ⟨h0_mem, fun _ => rfl⟩, fun ⟨h1, h2⟩ => h2 h1⟩
  rw [heq]
  exact hV_open.inter hdiff_closed.isOpen_compl

end DiscreteAndGlobalToricQuotient

section MeasureAndCocompactness

attribute [local instance] Place.Above.algebra Place.Above.finite

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E] [Fintype ι]

instance countable_finPlace : Countable (FinPlace K) :=
  Function.Injective.countable (f := Place.fin (K := K)) fun _ _ h => Place.fin.inj h

instance countable_localDiscQuot (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (v : FinPlace K) :
    Countable (LocalDiscQuot ω S hS v) := by
  let Q := LocalFinProd K E v ⧸ localToricKer ω S hS v
  have hQ_disc : DiscreteTopology Q :=
    QuotientGroup.discreteTopology_iff.mpr (isOpen_localToricKer ω S hS v)
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (LocalFinProd K E v)
  have : Countable D := hD_cnt.to_subtype
  have hex (q : Q) : ∃ d : D, QuotientGroup.mk (s := localToricKer ω S hS v) d.1 = q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hopen : IsOpen ((QuotientGroup.mk : LocalFinProd K E v → Q) ⁻¹'
        ({QuotientGroup.mk x} : Set Q)) :=
      (isOpen_discrete _).preimage QuotientGroup.continuous_mk
    obtain ⟨y, hy_pre, hyD⟩ := hD_dense.inter_open_nonempty _ hopen ⟨x, Set.mem_singleton _⟩
    exact ⟨⟨y, hyD⟩, Set.mem_singleton_iff.mp hy_pre⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun q₁ q₂ h =>
    (hf q₁).symm.trans ((congrArg (fun d : D =>
      QuotientGroup.mk (s := localToricKer ω S hS v) d.1) h).trans (hf q₂))
  have hQ_cnt : Countable Q := hf_inj.countable
  exact Countable.of_equiv Q Additive.ofMul.symm

instance countable_discToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) :
    Countable (DiscToricSpace ω S hS) := by
  classical
  let Pair := Σ v : FinPlace K, LocalDiscQuot ω S hS v
  let graph (d : DiscToricSpace ω S hS) : Finset Pair :=
    d.support.image fun v => (⟨v, d v⟩ : Pair)
  have hgraph_inj : Function.Injective graph := by
    intro d₁ d₂ h
    ext v
    by_cases hv₁ : d₁ v = 0
    · by_cases hv₂ : d₂ v = 0
      · rw [hv₁, hv₂]
      · exfalso
        have hmem : (⟨v, d₂ v⟩ : Pair) ∈ graph d₂ :=
          Finset.mem_image_of_mem _ (DFinsupp.mem_support_iff.mpr hv₂)
        rw [← h] at hmem
        obtain ⟨u, hu_supp, hu_eq⟩ := Finset.mem_image.mp hmem
        cases (Sigma.mk.inj hu_eq).1
        exact (DFinsupp.mem_support_iff.mp hu_supp) hv₁
    · have hmem : (⟨v, d₁ v⟩ : Pair) ∈ graph d₁ :=
        Finset.mem_image_of_mem _ (DFinsupp.mem_support_iff.mpr hv₁)
      rw [h] at hmem
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hmem
      obtain ⟨rfl, hval⟩ := Sigma.mk.inj hu_eq
      exact (eq_of_heq hval).symm
  exact hgraph_inj.countable

instance secondCountable_discToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) :
    SecondCountableTopology (DiscToricSpace ω S hS) :=
  DiscreteTopology.secondCountableTopology_of_countable

instance measurableSpace_discToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) :
    MeasurableSpace (DiscToricSpace ω S hS) := borel _

instance borelSpace_discToricSpace (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) :
    BorelSpace (DiscToricSpace ω S hS) := ⟨rfl⟩

/-- Surjectivity of `ideleToToric : Idele E → ToricGroup ω S hS`. -/
lemma ideleToToric_surjective (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    Function.Surjective (ideleToToric ω S hS hS_fin) := by
  rintro ⟨x, d⟩
  choose tv htv using fun v : FinPlace K =>
    QuotientGroup.mk_surjective (s := localToricKer ω S hS v) (Additive.toMul (d v))
  let tFun : (p : Place E) → p.Completionˣ := fun p =>
    match p with
    | .inf _ => 1
    | .fin w =>
      if w.comap (algebraMap K E) ∈ d.support then
        tv (w.comap (algebraMap K E)) ⟨.fin w, rfl⟩
      else 1
  have htFun : ∀ᶠ p : Place E in cofinite, tFun p ∈ p.subgroup := by
    rw [Place.eventually_iff_fin]
    have hsub : {w : FinPlace E | ¬ w.comap (algebraMap K E) ∉ d.support}.Finite := by
      refine (d.support.biUnion fun v =>
        (univ : Finset (FinPlace.Above (algebraMap K E) v)).map
          ⟨Subtype.val, Subtype.val_injective⟩).finite_toSet.subset ?_
      intro w hw
      have hwm : w.comap (algebraMap K E) ∈ d.support := not_not.mp hw
      simp only [Finset.coe_biUnion, Finset.coe_map, Function.Embedding.coeFn_mk,
        Finset.coe_univ, Set.image_univ, Set.mem_iUnion, Set.mem_range]
      exact ⟨w.comap (algebraMap K E), hwm, ⟨w, rfl⟩, rfl⟩
    filter_upwards [eventually_cofinite.mpr hsub] with w hw
    dsimp only [tFun]
    rw [ite_eq_right_iff.mpr fun h => (hw h).elim]
    exact (Place.fin w).subgroup.one_mem
  let t_fin : Idele E := ⟨tFun, htFun⟩
  have hlog_fin : archToricLog (K := K) (E := E) t_fin = 0 :=
    archToricLog_eq_zero_of_norm_eq_one fun _ => by simp [t_fin, tFun]
  have hdisc_fin : discToricProj ω S hS hS_fin t_fin = d := by
    ext v
    rw [discToricProj_apply]
    unfold ideleLocalDiscProj
    by_cases hv : v ∈ d.support
    · have heq : (fun w : Place.Above (algebraMap K E) (.fin v) => t_fin w.1) = tv v := by
        funext ⟨p, hp⟩
        rcases p with u_inf | w₀
        · exact (Place.not_isInf_fin v (hp ▸ (Place.isInf_comap (algebraMap K E)
            (.inf u_inf)).mpr (Place.isInf_inf u_inf))).elim
        · have hwc : w₀.comap (algebraMap K E) = v := Place.fin.inj hp
          subst hwc
          change (if w₀.comap (algebraMap K E) ∈ d.support then
            tv (w₀.comap (algebraMap K E)) ⟨.fin w₀, rfl⟩ else 1) =
              tv (w₀.comap (algebraMap K E)) ⟨.fin w₀, rfl⟩
          exact ite_eq_left_iff.mpr fun h => (h hv).elim
      rw [heq, htv v, ofMul_toMul]
    · have heq : (fun w : Place.Above (algebraMap K E) (.fin v) => t_fin w.1) = 1 := by
        funext ⟨p, hp⟩
        rcases p with u_inf | w₀
        · exact (Place.not_isInf_fin v (hp ▸ (Place.isInf_comap (algebraMap K E)
            (.inf u_inf)).mpr (Place.isInf_inf u_inf))).elim
        · have hwc : w₀.comap (algebraMap K E) = v := Place.fin.inj hp
          subst hwc
          change (if w₀.comap (algebraMap K E) ∈ d.support then
            tv (w₀.comap (algebraMap K E)) ⟨.fin w₀, rfl⟩ else 1) = 1
          exact ite_eq_right_iff.mpr fun h => (hv h).elim
      rw [heq, DFinsupp.notMem_support_iff.mp hv]
      apply Additive.toMul.injective
      change QuotientGroup.mk (s := localToricKer ω S hS v) 1 = 1
      simp
  refine ⟨archSingleLift x * t_fin, ?_⟩
  rw [ideleToToric_mul]
  unfold ideleToToric
  rw [archToricLog_archSingleLift, discToricProj_archSingleLift, hlog_fin, hdisc_fin]
  ext <;> simp

/-- Submultiplicativity of `toricGroupHeight` under addition on `ToricGroup ω S hS`. -/
lemma toricGroupHeight_add_le (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) (a b : ToricGroup ω S hS) :
    toricGroupHeight ω S hS (a + b) ≤
      toricGroupHeight ω S hS a * toricGroupHeight ω S hS b := by
  obtain ⟨s, rfl⟩ := ideleToToric_surjective ω S hS hS_fin a
  obtain ⟨t, rfl⟩ := ideleToToric_surjective ω S hS hS_fin b
  rw [← ideleToToric_mul, ← globalToricHeight_eq_toricGroupHeight,
    ← globalToricHeight_eq_toricGroupHeight, ← globalToricHeight_eq_toricGroupHeight]
  unfold globalToricHeight
  let F : Finset (Place K) :=
    (hasFiniteMulSupport_localToricHeight (K := K) (s * t)).toFinset ∪
      ((hasFiniteMulSupport_localToricHeight (K := K) s).toFinset ∪
        (hasFiniteMulSupport_localToricHeight (K := K) t).toFinset)
  have hst : (∏ᶠ v : Place K, localToricHeight K E v (s * t)) =
      ∏ v ∈ F, localToricHeight K E v (s * t) :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
      Finset.mem_coe.mpr (Finset.mem_union_left _
        ((hasFiniteMulSupport_localToricHeight (K := K) (s * t)).mem_toFinset.mpr hv))
  have hs : (∏ᶠ v : Place K, localToricHeight K E v s) = ∏ v ∈ F, localToricHeight K E v s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
      Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_left _
        ((hasFiniteMulSupport_localToricHeight (K := K) s).mem_toFinset.mpr hv)))
  have ht : (∏ᶠ v : Place K, localToricHeight K E v t) = ∏ v ∈ F, localToricHeight K E v t :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv =>
      Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_right _
        ((hasFiniteMulSupport_localToricHeight (K := K) t).mem_toFinset.mpr hv)))
  rw [hst, hs, ht, ← Finset.prod_mul_distrib]
  gcongr with v _
  · exact fun u _ => (zero_lt_one.trans_le (one_le_localToricHeight u (s * t))).le
  · exact localToricHeightLocal_mul_le v (fun w => s w.1) (fun w => t w.1)

/-- Product Lebesgue Haar measure on `ArchToricSpace K E = ∏_v ℝ^{n_v - 1}`. -/
def archHaar (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] : Measure (ArchToricSpace K E) :=
  Measure.pi fun v => Measure.pi fun _ : RemInfFiber K E v => (volume : Measure ℝ)

instance isAddLeftInvariant_archHaar : (archHaar K E).IsAddLeftInvariant := by
  unfold archHaar
  infer_instance

/-- Global product Haar measure `(archHaar K E).prod Measure.count` on `ToricGroup ω S hS`. -/
def toricHaar (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) : Measure (ToricGroup ω S hS) :=
  (archHaar K E).prod Measure.count

instance isAddHaarMeasure_archHaar : (archHaar K E).IsAddHaarMeasure := by
  let B : Set (ArchToricSpace K E) :=
    Set.univ.pi fun v => Set.univ.pi fun _ : RemInfFiber K E v => Set.Icc (-1 : ℝ) 1
  have hB_cpt : IsCompact B :=
    isCompact_univ_pi fun v => isCompact_univ_pi fun _ => isCompact_Icc
  have hB_nhds : B ∈ 𝓝 (0 : ArchToricSpace K E) := by
    rw [nhds_pi]
    refine Filter.pi_mem_pi Set.finite_univ fun v _ => ?_
    rw [nhds_pi]
    refine Filter.pi_mem_pi Set.finite_univ fun _ _ => ?_
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  have hB_int : (interior B).Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr hB_nhds⟩
  have hB_vol : archHaar K E B =
      ∏ v : InfinitePlace K, ∏ _u : RemInfFiber K E v, (2 : ℝ≥0∞) := by
    unfold archHaar B
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun _ _ => ?_
    rw [Real.volume_Icc]
    norm_num
  have h0 : archHaar K E B ≠ 0 := by
    rw [hB_vol]
    exact Finset.prod_ne_zero_iff.mpr fun v _ =>
      Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num
  have htop : archHaar K E B ≠ ⊤ := by
    rw [hB_vol]
    exact ENNReal.prod_ne_top fun v _ => ENNReal.prod_ne_top fun _ _ => by norm_num
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (archHaar K E) B hB_cpt hB_int h0 htop

instance isAddHaarMeasure_toricHaar (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) : (toricHaar ω S hS).IsAddHaarMeasure := by
  have : (toricHaar ω S hS).IsAddLeftInvariant := by
    unfold toricHaar; infer_instance
  let B_arch : Set (ArchToricSpace K E) :=
    Set.univ.pi fun v => Set.univ.pi fun _ : RemInfFiber K E v => Set.Icc (-1 : ℝ) 1
  let B : Set (ToricGroup ω S hS) := B_arch ×ˢ ({0} : Set (DiscToricSpace ω S hS))
  have hBa_cpt : IsCompact B_arch :=
    isCompact_univ_pi fun v => isCompact_univ_pi fun _ => isCompact_Icc
  have hB_cpt : IsCompact B := hBa_cpt.prod isCompact_singleton
  have hBa_nhds : B_arch ∈ 𝓝 (0 : ArchToricSpace K E) := by
    rw [nhds_pi]
    refine Filter.pi_mem_pi Set.finite_univ fun v _ => ?_
    rw [nhds_pi]
    exact Filter.pi_mem_pi Set.finite_univ fun _ _ => Icc_mem_nhds (by norm_num) (by norm_num)
  have hB_nhds : B ∈ 𝓝 (0 : ToricGroup ω S hS) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hBa_nhds ((isOpen_discrete ({0} : Set _)).mem_nhds rfl)
  have hB_int : (interior B).Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr hB_nhds⟩
  have hB_vol : toricHaar ω S hS B = archHaar K E B_arch := by
    unfold toricHaar B
    rw [Measure.prod_prod, Measure.count_singleton, mul_one]
  have h0 : toricHaar ω S hS B ≠ 0 := by
    rw [hB_vol]
    exact ((archHaar K E).measure_pos_of_mem_nhds hBa_nhds).ne'
  have htop : toricHaar ω S hS B ≠ ⊤ := by
    rw [hB_vol]
    exact hBa_cpt.measure_lt_top.ne
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ B hB_cpt hB_int h0 htop

/-- Purely archimedean sublattice `Γ_V = {x ∈ V_T | (x, 0) ∈ toricLattice} ≤ ArchToricSpace K E`. -/
def archToricLattice (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) : AddSubgroup (ArchToricSpace K E) where
  carrier := {x | (x, (0 : DiscToricSpace ω S hS)) ∈ toricLattice ω S hS hS_fin}
  zero_mem' := (toricLattice ω S hS hS_fin).zero_mem
  add_mem' {a b} ha hb := by
    have h := (toricLattice ω S hS hS_fin).add_mem ha hb
    simpa using h
  neg_mem' {a} ha := by
    have h := (toricLattice ω S hS hS_fin).neg_mem ha
    simpa using h

instance discreteTopology_archToricLattice (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    DiscreteTopology (archToricLattice ω S hS hS_fin) := by
  let emb (x : archToricLattice ω S hS hS_fin) : toricLattice ω S hS hS_fin :=
    ⟨(x.1, 0), x.2⟩
  have hemb_cont : Continuous emb :=
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
  apply discreteTopology_of_isOpen_singleton_zero
  rw [← Set.preimage_image_eq ({0} : Set (archToricLattice ω S hS hS_fin)) hemb_inj]
  exact (isOpen_discrete _).preimage hemb_cont

/-- Dirichlet's unit theorem gives full `ℝ`-span of `archToricLattice ω S hS hS_fin` inside
`ArchToricSpace K E`. -/
lemma span_archToricLattice (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    Submodule.span ℝ (archToricLattice ω S hS hS_fin : Set (ArchToricSpace K E)) = ⊤ := by
  let eqv : InfinitePlace E ≃ places E (∅ : Set Nat.Primes) :=
    { toFun := fun w => ⟨.inf w, inf_mem_places w⟩
      invFun := fun p => match p with
        | ⟨.inf w, _⟩ => w
        | ⟨.fin _, hw⟩ => False.elim hw
      left_inv := fun _ => rfl
      right_inv := fun p => by
        rcases p with ⟨w_inf | w_fin, hw⟩
        · rfl
        · exact False.elim hw }
  let instFinPlaces : Fintype (places E (∅ : Set Nat.Primes)) := Fintype.ofEquiv (InfinitePlace E) eqv
  have : Finite (places E (∅ : Set Nat.Primes)) := instFinPlaces.finite
  cases nonempty_fintype (places E (∅ : Set Nat.Primes))
  let SU := Additive (SUnits E (∅ : Set Nat.Primes))
  let φ : SU →+ DiscToricSpace ω S hS :=
    { toFun := fun u => discToricProj ω S hS hS_fin (Idele.diag u.toMul.1)
      map_zero' := by
        change discToricProj ω S hS hS_fin (Idele.diag 1) = 0
        rw [map_one, discToricProj_one]
      map_add' := fun a b => by
        change discToricProj ω S hS hS_fin (Idele.diag (a.toMul.1 * b.toMul.1)) = _
        rw [map_mul, discToricProj_mul] }
  have hrange_fin : (Set.range φ).Finite := by
    have hball_cpt : IsCompact (Idele.unitBall E) := Idele.isCompact_unitBall E
    have himg_cpt : IsCompact (discToricProj ω S hS hS_fin '' Idele.unitBall E) :=
      hball_cpt.image (continuous_discToricProj ω S hS hS_fin)
    have himg_fin : (discToricProj ω S hS hS_fin '' Idele.unitBall E).Finite :=
      himg_cpt.finite_of_discrete
    refine himg_fin.subset ?_
    rintro _ ⟨u, rfl⟩
    have hlvl : Idele.diag u.toMul.1 ∈ Idele.level (K := E) ∅ := by
      rw [Idele.mem_level]
      rintro (w_inf | w_fin) _
      · simp
      · rw [Place.mem_subgroup_fin, Idele.diag_apply_val, Place.norm_algebraMap]
        exact u.toMul.2 w_fin (by simp)
    obtain ⟨y, hy_ball, hy_open⟩ := Idele.exists_unitBall hlvl
    let K_disc : Subgroup (Idele E) :=
      { carrier := {t | discToricProj ω S hS hS_fin t = 0}
        one_mem' := discToricProj_one ω S hS hS_fin
        mul_mem' := fun {a b} ha hb => by
          change discToricProj ω S hS hS_fin (a * b) = 0
          rw [discToricProj_mul, ha, hb, add_zero]
        inv_mem' := fun {a} ha => by
          have h0 : discToricProj ω S hS hS_fin (a⁻¹ * a) = 0 := by
            rw [inv_mul_cancel, discToricProj_one]
          rw [discToricProj_mul, ha, add_zero] at h0
          exact h0 }
    have hK_open : IsOpen (K_disc : Set (Idele E)) :=
      (isOpen_discrete ({0} : Set _)).preimage (continuous_discToricProj ω S hS hS_fin)
    have hdiv : Idele.diag u.toMul.1 / y ∈ K_disc := hy_open K_disc hK_open
    refine ⟨y, hy_ball, ?_⟩
    have hmul : Idele.diag u.toMul.1 = (Idele.diag u.toMul.1 / y) * y := (div_mul_cancel _ _).symm
    change discToricProj ω S hS hS_fin y = discToricProj ω S hS hS_fin (Idele.diag u.toMul.1)
    rw [hmul, discToricProj_mul, show discToricProj ω S hS hS_fin (Idele.diag u.toMul.1 / y) = 0
      from hdiv, zero_add]
  have : Finite φ.range := hrange_fin.to_subtype
  have : Finite (SU ⧸ φ.ker) := Finite.of_equiv φ.range (QuotientAddGroup.quotientKerEquivRange φ).symm
  let M : ℕ := Nat.card (SU ⧸ φ.ker)
  have hM_pos : 0 < M := Nat.card_pos
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hMu_ker (u : SU) : M • u ∈ φ.ker := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    have hpow : (Multiplicative.ofAdd (QuotientAddGroup.mk (s := φ.ker) u)) ^ M = 1 := by
      have : Finite (Multiplicative (SU ⧸ φ.ker)) :=
        inferInstanceAs (Finite (SU ⧸ φ.ker))
      cases nonempty_fintype (Multiplicative (SU ⧸ φ.ker))
      have hcard : Fintype.card (Multiplicative (SU ⧸ φ.ker)) = M := by
        rw [← Nat.card_eq_fintype_card]; rfl
      rw [← hcard]
      exact pow_card_eq_one
    exact Multiplicative.ofAdd.injective hpow
  let projL : (places E (∅ : Set Nat.Primes) → ℝ) →ₗ[ℝ] ArchToricSpace K E :=
    { toFun := fun z v u =>
        z ⟨.inf u.1.1, inf_mem_places _⟩ / ((Place.inf u.1.1).deg : ℝ) -
          (1 / (Fintype.card (InfFiber K E v) : ℝ)) *
            ∑ w : InfFiber K E v, z ⟨.inf w.1, inf_mem_places _⟩ / ((Place.inf w.1).deg : ℝ)
      map_add' := fun a b => by
        ext v u
        simp only [Pi.add_apply, add_div, Finset.sum_add_distrib]
        ring
      map_smul' := fun c a => by
        ext v u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_div_assoc, ← Finset.mul_sum]
        ring }
  have hproj_log (u : SU) :
      projL (SUnits.logMap u) =
        archToricLog (K := K) (E := E) (Idele.diag u.toMul.1) := by
    ext v r
    dsimp only [projL, archToricLog, LinearMap.coe_mk, AddHom.coe_mk]
    have hval (w : InfinitePlace E) :
        SUnits.logMap u ⟨.inf w, inf_mem_places _⟩ / ((Place.inf w).deg : ℝ) =
          Real.log ‖(Idele.diag u.toMul.1 (.inf w) : (Place.inf w).Completion)‖ := by
      rw [SUnits.logMap_apply, Idele.diag_apply_val, Place.norm_algebraMap]
      have hd : ((Place.inf w).deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Place.inf w).deg_pos.ne'
      exact mul_div_cancel_left₀ _ hd
    simp_rw [hval]
  have hproj_surj : ∀ x : ArchToricSpace K E,
      ∃ z ∈ SUnits.zeroSum (places E (∅ : Set Nat.Primes)) ℝ, projL z = x := by
    intro x
    let zfun (p : places E (∅ : Set Nat.Primes)) : ℝ :=
      match p with
      | ⟨.inf w, _⟩ =>
        ((Place.inf w).deg : ℝ) * extendZeroSum (x (w.comap (algebraMap K E))) ⟨w, rfl⟩
      | ⟨.fin _, hw⟩ => False.elim hw
    have hz_zero : ∑ p : places E (∅ : Set Nat.Primes), zfun p = 0 := by
      rw [← eqv.sum_comp]
      change ∑ w : InfinitePlace E,
        ((Place.inf w).deg : ℝ) * extendZeroSum (x (w.comap (algebraMap K E))) ⟨w, rfl⟩ = 0
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : InfinitePlace E => w.comap (algebraMap K E))
        (fun _ _ => mem_univ _)]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hfib : (∑ w ∈ univ.filter (fun w : InfinitePlace E => w.comap (algebraMap K E) = v),
          ((Place.inf w).deg : ℝ) * extendZeroSum (x (w.comap (algebraMap K E))) ⟨w, rfl⟩) =
          ((Place.inf (archBasepoint K E v).1).deg : ℝ) *
            ∑ w : InfFiber K E v, extendZeroSum (x v) w := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2⟩ : InfFiber K E v))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨mem_univ _, w.2⟩, Subtype.ext rfl⟩) ?_
        intro w hw
        have hw_eq := (Finset.mem_filter.mp hw).2
        have hdeg := deg_eq_of_infFiber (K := K) (E := E) ⟨w, hw_eq⟩ (archBasepoint K E v)
        rw [hdeg]
        cases hw_eq
        rfl
      rw [hfib, sum_extendZeroSum, mul_zero]
    refine ⟨zfun, hz_zero, ?_⟩
    ext v r
    dsimp only [projL, LinearMap.coe_mk, AddHom.coe_mk, zfun]
    have hdiv (w : InfFiber K E v) :
        (((Place.inf w.1).deg : ℝ) * extendZeroSum (x (w.1.comap (algebraMap K E))) ⟨w.1, rfl⟩) /
          ((Place.inf w.1).deg : ℝ) = extendZeroSum (x v) w := by
      have hd : ((Place.inf w.1).deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Place.inf w.1).deg_pos.ne'
      rw [mul_div_cancel_left₀ _ hd]
      cases w with | mk w₀ hw₀ => subst hw₀; rfl
    rw [hdiv r.1]
    have hsum0 : (∑ w : InfFiber K E v,
        (((Place.inf w.1).deg : ℝ) * extendZeroSum (x (w.1.comap (algebraMap K E))) ⟨w.1, rfl⟩) /
          ((Place.inf w.1).deg : ℝ)) = 0 := by
      simp_rw [hdiv]
      exact sum_extendZeroSum (x v)
    rw [hsum0, mul_zero, sub_zero, extendZeroSum_ne (x v) r.2]
  rw [eq_top_iff]
  intro x _
  obtain ⟨z, hz_zero, rfl⟩ := hproj_surj x
  have hz_mem : z ∈ Submodule.span ℝ
      (Set.range (SUnits.logMap (K := E) (S := (∅ : Set Nat.Primes)))) := by
    rw [SUnits.span_logMap]
    exact hz_zero
  suffices hsub : z ∈ Submodule.comap projL
      (Submodule.span ℝ (archToricLattice ω S hS hS_fin : Set (ArchToricSpace K E))) from hsub
  refine Submodule.span_le.mpr ?_ hz_mem
  rintro _ ⟨u, rfl⟩
  change projL (SUnits.logMap u) ∈
    Submodule.span ℝ (archToricLattice ω S hS hS_fin : Set (ArchToricSpace K E))
  rw [hproj_log u]
  have hMu_mem : archToricLog (K := K) (E := E) (Idele.diag (M • u).toMul.1) ∈
      archToricLattice ω S hS hS_fin := by
    change (archToricLog (Idele.diag (M • u).toMul.1), (0 : DiscToricSpace ω S hS)) ∈
      toricLattice ω S hS hS_fin
    rw [mem_toricLattice_iff]
    refine ⟨QuotientGroup.mk (M • u).toMul.1, ?_⟩
    have hd0 : discToricProj ω S hS hS_fin (Idele.diag (M • u).toMul.1) = 0 := hMu_ker u
    change ideleToToric ω S hS hS_fin (Idele.diag (M • u).toMul.1) = _
    unfold ideleToToric
    rw [hd0]
  have hscale : archToricLog (K := K) (E := E) (Idele.diag (M • u).toMul.1) =
      (M : ℝ) • archToricLog (K := K) (E := E) (Idele.diag u.toMul.1) := by
    have hpow : (M • u).toMul.1 = u.toMul.1 ^ M := by
      induction M with
      | zero => simp [toMul_zero]
      | succ k ih =>
        rw [succ_nsmul, toMul_add, pow_succ, Submonoid.coe_mul, ih]
    rw [hpow, map_pow]
    clear hMu_mem hpow hM_pos hM_ne hMu_ker
    induction M with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, archToricLog_mul, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hspan_Mu : ((M : ℝ) • archToricLog (K := K) (E := E) (Idele.diag u.toMul.1)) ∈
      Submodule.span ℝ (archToricLattice ω S hS hS_fin : Set (ArchToricSpace K E)) := by
    rw [← hscale]
    exact Submodule.subset_span hMu_mem
  simpa [smul_smul, inv_mul_cancel₀ hM_ne] using
    Submodule.smul_mem _ (M : ℝ)⁻¹ hspan_Mu

/-- Existence of an `ℝ`-basis of `ArchToricSpace K E` contained in `archToricLattice`. -/
lemma exists_archToricLattice_basis (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ∃ (I : Set (ArchToricSpace K E)),
      I ⊆ (archToricLattice ω S hS hS_fin : Set (ArchToricSpace K E)) ∧
      ∃ b : Module.Basis I ℝ (ArchToricSpace K E), ∀ i : I, b i = (i : ArchToricSpace K E) := by
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ :=
    exists_linearIndependent ℝ (archToricLattice ω S hS hS_fin : Set (ArchToricSpace K E))
  rw [span_archToricLattice ω S hS hS_fin] at hI_span
  have hrange : Submodule.span ℝ (Set.range ((↑) : I → ArchToricSpace K E)) = ⊤ := by
    rwa [Subtype.range_coe]
  refine ⟨I, hI_sub, Module.Basis.mk hI_ind hrange.ge, fun i => ?_⟩
  simp [Module.Basis.mk_apply]

/-- Cocompactness of `toricLattice ω S hS hS_fin` inside `ToricGroup ω S hS`. -/
instance compactSpace_toricQuotient (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    CompactSpace (ToricGroup ω S hS ⧸ toricLattice ω S hS hS_fin) := by
  let K_disc : Subgroup (Idele E) :=
    { carrier := {t | discToricProj ω S hS hS_fin t = 0}
      one_mem' := discToricProj_one ω S hS hS_fin
      mul_mem' := fun {a b} ha hb => by
        change discToricProj ω S hS hS_fin (a * b) = 0
        rw [discToricProj_mul, ha, hb, add_zero]
      inv_mem' := fun {a} ha => by
        have h0 : discToricProj ω S hS hS_fin (a⁻¹ * a) = 0 := by
          rw [inv_mul_cancel, discToricProj_one]
        rw [discToricProj_mul, ha, add_zero] at h0
        exact h0 }
  have hK_open : IsOpen (K_disc : Set (Idele E)) :=
    (isOpen_discrete ({0} : Set _)).preimage (continuous_discToricProj ω S hS hS_fin)
  let H_fin : Subgroup (Idele E) := K_disc ⊔ (Idele.diag (K := E)).range
  have hH_open : IsOpen (H_fin : Set (Idele E)) := by
    have hcov : (H_fin : Set (Idele E)) =
        ⋃ h : H_fin, (fun x : Idele E => (h : Idele E) * x) '' (K_disc : Set (Idele E)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun hx => ⟨⟨x, hx⟩, 1, K_disc.one_mem, mul_one x⟩,
        fun ⟨⟨h, hh⟩, u, hu, hux⟩ =>
          hux ▸ H_fin.mul_mem hh ((le_sup_left : K_disc ≤ H_fin) hu)⟩
    rw [hcov]
    exact isOpen_iUnion fun h => (Homeomorph.mulLeft (h : Idele E)).isOpenMap _ hK_open
  have hH_fi : H_fin.FiniteIndex := Idele.finiteIndex hH_open le_sup_right
  have : Finite (Idele E ⧸ H_fin) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Idele E ⧸ H_fin) := Fintype.ofFinite _
  choose rep hrep using fun c : Idele E ⧸ H_fin => QuotientGroup.mk_surjective c
  obtain ⟨I, hI_sub, b, hb⟩ := exists_archToricLattice_basis ω S hS hS_fin
  have : Finite I := Module.Finite.finite_basis b
  let _ : Fintype I := Fintype.ofFinite I
  let P_box : Set (I → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hP_cpt : IsCompact P_box := isCompact_univ_pi fun _ => isCompact_Icc
  let linMap (r : I → ℝ) : ArchToricSpace K E := ∑ i : I, r i • b i
  have hlin_cont : Continuous linMap :=
    continuous_finsetSum univ fun i _ => (continuous_apply i).smul continuous_const
  let P_arch : Set (ArchToricSpace K E) := linMap '' P_box
  have hPa_cpt : IsCompact P_arch := hP_cpt.image hlin_cont
  let C_tot : Set (ToricGroup ω S hS) :=
    ⋃ c : Idele E ⧸ H_fin,
      (fun x : ArchToricSpace K E => ideleToToric ω S hS hS_fin (rep c) + (x, 0)) '' P_arch
  have hC_cpt : IsCompact C_tot :=
    isCompact_iUnion fun c => hPa_cpt.image ((continuous_const).add
      (continuous_id.prodMk continuous_const))
  let qMap : ToricGroup ω S hS → ToricGroup ω S hS ⧸ toricLattice ω S hS hS_fin :=
    QuotientAddGroup.mk
  have hsurj : qMap '' C_tot = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨t, htp⟩ := ideleToToric_surjective ω S hS hS_fin p
    let c : Idele E ⧸ H_fin := QuotientGroup.mk t
    have hmem : (rep c)⁻¹ * t ∈ H_fin := QuotientGroup.eq.mp (hrep c)
    rw [Subgroup.mem_sup] at hmem
    obtain ⟨u, hu_ker, _, ⟨α, rfl⟩, huα⟩ := hmem
    have ht_eq : t = rep c * u * Idele.diag α := by
      calc
        t = rep c * ((rep c)⁻¹ * t) := (mul_inv_cancel_left (rep c) t).symm
        _ = rep c * (u * Idele.diag α) := by rw [huα]
        _ = rep c * u * Idele.diag α := (mul_assoc _ _ _).symm
    have hp_eq : p = ideleToToric ω S hS hS_fin (rep c) +
        (archToricLog (K := K) (E := E) u, 0) +
        ideleToToric ω S hS hS_fin (Idele.diag α) := by
      rw [← htp, ht_eq, ideleToToric_mul, ideleToToric_mul]
      congr 2
      unfold ideleToToric
      rw [show discToricProj ω S hS hS_fin u = 0 from hu_ker]
    let y : ArchToricSpace K E := archToricLog (K := K) (E := E) u
    let coeff := b.repr y
    let x_frac : ArchToricSpace K E := ∑ i : I, Int.fract (coeff i) • b i
    have hx_mem : x_frac ∈ P_arch :=
      ⟨fun i => Int.fract (coeff i),
        fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    let γ_arch : ArchToricSpace K E := ∑ i : I, ⌊coeff i⌋ • b i
    have hγa_mem : (γ_arch, (0 : DiscToricSpace ω S hS)) ∈ toricLattice ω S hS hS_fin := by
      change γ_arch ∈ archToricLattice ω S hS hS_fin
      refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ ?_ _
      rw [hb i]
      exact hI_sub i.2
    have hy_split : y = x_frac + γ_arch := by
      conv_lhs => rw [← b.sum_repr y]
      change (∑ i : I, coeff i • b i) =
        (∑ i : I, Int.fract (coeff i) • b i) + ∑ i : I, ⌊coeff i⌋ • b i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, Int.fract_add_floor]
    have hdiag_mem : ideleToToric ω S hS hS_fin (Idele.diag α) ∈ toricLattice ω S hS hS_fin := by
      rw [mem_toricLattice_iff]
      exact ⟨QuotientGroup.mk α, rfl⟩
    refine ⟨ideleToToric ω S hS hS_fin (rep c) + (x_frac, 0),
      Set.mem_iUnion.mpr ⟨c, x_frac, hx_mem, rfl⟩, ?_⟩
    dsimp only [qMap]
    rw [QuotientAddGroup.eq]
    have hdiff : -(ideleToToric ω S hS hS_fin (rep c) + (x_frac, 0)) + p =
        (γ_arch, 0) + ideleToToric ω S hS hS_fin (Idele.diag α) := by
      rw [hp_eq]
      change -(ideleToToric ω S hS hS_fin (rep c) + (x_frac, 0)) +
        (ideleToToric ω S hS hS_fin (rep c) + (y, 0) +
          ideleToToric ω S hS hS_fin (Idele.diag α)) = _
      have hy_prod : (y, (0 : DiscToricSpace ω S hS)) = (x_frac, 0) + (γ_arch, 0) := by
        ext <;> simp [hy_split]
      rw [hy_prod]
      abel
    rw [hdiff]
    exact (toricLattice ω S hS hS_fin).add_mem hγa_mem hdiag_mem
  exact ⟨hsurj ▸ hC_cpt.image QuotientAddGroup.continuous_mk⟩

/-- Existence of a measurable finite-volume fundamental domain for `toricLattice` in
`ToricGroup ω S hS` with positive finite Haar volume. -/
lemma exists_toricFundDomain (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ∃ s : Set (ToricGroup ω S hS),
      IsAddFundamentalDomain (toricLattice ω S hS hS_fin) s (toricHaar ω S hS) ∧
      toricHaar ω S hS s ≠ 0 ∧
      toricHaar ω S hS s ≠ ⊤ := by
  let qMap : ToricGroup ω S hS → ToricGroup ω S hS ⧸ toricLattice ω S hS hS_fin :=
    QuotientAddGroup.mk
  have hq_open : IsOpenMap qMap := QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap
  choose U_x hU_cpt hU_nhds using fun x : ToricGroup ω S hS => exists_compact_mem_nhds x
  have hcov : (Set.univ : Set (ToricGroup ω S hS ⧸ toricLattice ω S hS hS_fin)) ⊆
      ⋃ x : ToricGroup ω S hS, qMap '' interior (U_x x) := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact Set.mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hU_nhds x), rfl⟩
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x => qMap '' interior (U_x x))
    (fun x => hq_open _ isOpen_interior) hcov
  let K_big : Set (ToricGroup ω S hS) := ⋃ x ∈ F, U_x x
  have hK_cpt : IsCompact K_big := F.isCompact_biUnion fun x _ => hU_cpt x
  obtain ⟨s, hs_sub, hs_meas, hs_uniq⟩ :=
    Thesis.tile_add (toricLattice ω S hS hS_fin) K_big hK_cpt.measurableSet fun y => by
      have hqy : qMap y ∈ ⋃ x ∈ F, qMap '' interior (U_x x) := hF_cov (Set.mem_univ _)
      simp only [Set.mem_iUnion, Set.mem_image] at hqy
      obtain ⟨x₀, hx₀F, z, hz_int, hqz⟩ := hqy
      have hdiff : -y + z ∈ toricLattice ω S hS hS_fin := QuotientAddGroup.eq.mp hqz.symm
      refine ⟨⟨-y + z, hdiff⟩, ?_⟩
      change (-y + z) + y ∈ K_big
      have hzy : (-y + z) + y = z := by abel
      rw [hzy]
      exact Set.mem_biUnion hx₀F (interior_subset hz_int)
  have hfd : IsAddFundamentalDomain (toricLattice ω S hS hS_fin) s (toricHaar ω S hS) :=
    .mk' hs_meas.nullMeasurableSet hs_uniq
  have hlt_top : toricHaar ω S hS s < ⊤ :=
    (measure_mono hs_sub).trans_lt hK_cpt.measure_lt_top
  have hne_zero : toricHaar ω S hS s ≠ 0 := by
    intro h0
    have : Countable (toricLattice ω S hS hS_fin) := countable_of_Lindelof_of_discrete
    have huniv0 : toricHaar ω S hS Set.univ = 0 :=
      hfd.measure_zero_of_invariant Set.univ (fun _ => by ext; simp) (by simpa using h0)
    exact ((toricHaar ω S hS).measure_pos_of_mem_nhds (x := (0 : ToricGroup ω S hS)) Filter.univ_mem).ne' huniv0
  exact ⟨s, hfd, hne_zero, hlt_top.ne⟩

/-- Chosen measurable finite-volume fundamental domain for `toricLattice` in `ToricGroup`. -/
def toricFundDomain (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) : Set (ToricGroup ω S hS) :=
  (exists_toricFundDomain ω S hS hS_fin).choose

lemma isAddFundamentalDomain_toricFundDomain (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    IsAddFundamentalDomain (toricLattice ω S hS hS_fin)
      (toricFundDomain ω S hS hS_fin) (toricHaar ω S hS) :=
  (exists_toricFundDomain ω S hS hS_fin).choose_spec.1

lemma toricFundDomain_vol_pos (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    0 < (toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin) :=
  ENNReal.toReal_pos
    (exists_toricFundDomain ω S hS hS_fin).choose_spec.2.1
    (exists_toricFundDomain ω S hS hS_fin).choose_spec.2.2

lemma toricFundDomain_measure_ne_top (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    toricHaar ω S hS (toricFundDomain ω S hS hS_fin) ≠ ⊤ :=
  (exists_toricFundDomain ω S hS hS_fin).choose_spec.2.2

end MeasureAndCocompactness

section CharactersAndPoisson

attribute [local instance] Place.Above.algebra Place.Above.finite

variable {K E ι : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [IsGalois K E] [Fintype ι]

/-- `AddCircle (1 : ℝ)` is Baer injective as a `ℤ`-module. -/
lemma baer_int_addCircle : Module.Baer ℤ (AddCircle (1 : ℝ)) := by
  intro I g
  obtain ⟨d, rfl⟩ := Submodule.IsPrincipal.principal I
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by simpa using Ideal.mem_span_singleton.mp hx
    subst hx0
    have h0 : (⟨0, hx⟩ : Ideal.span ({0} : Set ℤ)) = 0 := Subtype.ext rfl
    simp only [h0, map_zero]
  · let q : AddCircle (1 : ℝ) :=
      DivisibleBy.div (g ⟨d, Ideal.subset_span (Set.mem_singleton d)⟩) d
    have hq : d • q = g ⟨d, Ideal.subset_span (Set.mem_singleton d)⟩ :=
      DivisibleBy.div_cancel _ hd
    refine ⟨(LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight q, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change (d * k) • q = g ⟨d * k, hx⟩
    have heq : (⟨d * k, hx⟩ : Ideal.span ({d} : Set ℤ)) =
        k • ⟨d, Ideal.subset_span (Set.mem_singleton d)⟩ :=
      Subtype.ext (mul_comm d k)
    rw [heq, map_smul, ← hq, ← mul_smul, mul_comm k d]

/-- Simultaneous `ℤ`-basis of `archToricLattice` and `ℝ`-basis of `ArchToricSpace K E`. -/
lemma exists_archToricLattice_intBasis (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ∃ (n : ℕ) (bℤ : Module.Basis (Fin n) ℤ (archToricLattice ω S hS hS_fin))
      (bℝ : Module.Basis (Fin n) ℝ (ArchToricSpace K E)),
      ∀ i : Fin n, bℝ i = (bℤ i : ArchToricSpace K E) := by
  obtain ⟨I, hI_sub, b, hb⟩ := exists_archToricLattice_basis ω S hS hS_fin
  have : Finite I := Module.Finite.finite_basis b
  cases nonempty_fintype I
  let bLat (i : I) : archToricLattice ω S hS hS_fin := ⟨b i, hb i ▸ hI_sub i.2⟩
  let L₀ : AddSubgroup (archToricLattice ω S hS hS_fin) :=
    AddSubgroup.closure (Set.range bLat)
  let P_box : Set (I → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hP_cpt : IsCompact P_box := isCompact_univ_pi fun _ => isCompact_Icc
  let linMap (r : I → ℝ) : ArchToricSpace K E := ∑ i : I, r i • b i
  have hlin_cont : Continuous linMap :=
    continuous_finsetSum univ fun i _ => (continuous_apply i).smul continuous_const
  let P_arch : Set (ArchToricSpace K E) := linMap '' P_box
  have hPa_cpt : IsCompact P_arch := hP_cpt.image hlin_cont
  let R₀ : Set (archToricLattice ω S hS hS_fin) := Subtype.val ⁻¹' P_arch
  have hR₀_fin : R₀.Finite := by
    have hclosed : IsClosed (archToricLattice ω S hS hS_fin : Set (ArchToricSpace K E)) :=
      AddSubgroup.isClosed_of_discreteTopology
    have hinter_cpt : IsCompact (P_arch ∩ (archToricLattice ω S hS hS_fin : Set _)) :=
      hPa_cpt.inter_right hclosed
    have hemb : Topology.IsClosedEmbedding
        (Subtype.val : archToricLattice ω S hS hS_fin → ArchToricSpace K E) :=
      hclosed.isClosedEmbedding_subtypeVal
    have himg_eq : Subtype.val '' R₀ = P_arch ∩ (archToricLattice ω S hS hS_fin : Set _) := by
      ext x
      simp only [R₀, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
      exact ⟨fun ⟨γ, hγ, hval⟩ => ⟨hval ▸ hγ, hval ▸ γ.2⟩,
        fun ⟨hxP, hxL⟩ => ⟨⟨x, hxL⟩, hxP, rfl⟩⟩
    have hR_cpt : IsCompact R₀ := by
      rw [hemb.isEmbedding.isCompact_iff, himg_eq]
      exact hinter_cpt
    exact hR_cpt.finite_of_discrete
  have hquot_fin : Finite (archToricLattice ω S hS hS_fin ⧸ L₀) := by
    have : Finite R₀ := hR₀_fin.to_subtype
    let qL : R₀ → archToricLattice ω S hS hS_fin ⧸ L₀ :=
      fun r => QuotientAddGroup.mk (s := L₀) r.1
    refine Finite.of_surjective qL fun q => ?_
    obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk_surjective q
    let c := b.repr γ.1
    let γ_fl : archToricLattice ω S hS hS_fin := ∑ i : I, ⌊c i⌋ • bLat i
    have hfl_mem : γ_fl ∈ L₀ :=
      AddSubgroup.sum_mem _ fun i _ =>
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
    let γ_fr : archToricLattice ω S hS hS_fin := γ - γ_fl
    have hfr_val : γ_fr.1 = ∑ i : I, Int.fract (c i) • b i := by
      change γ.1 - (∑ i : I, ⌊c i⌋ • bLat i).1 = _
      have hcoe : (∑ i : I, ⌊c i⌋ • bLat i).1 = ∑ i : I, ⌊c i⌋ • b i := by
        simp [bLat]
      rw [hcoe]
      conv_lhs => rw [← b.sum_repr γ.1]
      change (∑ i : I, c i • b i) - (∑ i : I, ⌊c i⌋ • b i) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, Int.fract]
    have hfr_mem : γ_fr ∈ R₀ := by
      change γ_fr.1 ∈ P_arch
      rw [hfr_val]
      exact ⟨fun i => Int.fract (c i),
        fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    refine ⟨⟨γ_fr, hfr_mem⟩, ?_⟩
    dsimp only [qL]
    rw [QuotientAddGroup.eq]
    have hdiff : -γ_fr + γ = γ_fl := by simp [γ_fr]
    rwa [hdiff]
  let N₀ : ℕ := Nat.card (archToricLattice ω S hS hS_fin ⧸ L₀)
  have hN₀_pos : 0 < N₀ := Nat.card_pos
  have hN₀_ne : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀_pos.ne'
  let bScale (i : I) : ArchToricSpace K E := (N₀ : ℝ)⁻¹ • b i
  have hbScale_real : LinearIndependent ℝ bScale := by
    refine Fintype.linearIndependent_iff.mpr fun r hr i => ?_
    have hsum : ∑ j : I, (r j * (N₀ : ℝ)⁻¹) • b j = 0 := by
      simpa [bScale, smul_smul] using hr
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum i
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hN₀_ne)
  have hbScale_int : LinearIndependent ℤ bScale :=
    hbScale_real.restrict_scalars' ℤ
  let N_sub : Submodule ℤ (ArchToricSpace K E) :=
    (archToricLattice ω S hS hS_fin).toIntSubmodule
  have hN_le : N_sub ≤ Submodule.span ℤ (Set.range bScale) := by
    intro x hx
    let γ : archToricLattice ω S hS hS_fin := ⟨x, hx⟩
    have hN₀γ : N₀ • γ ∈ L₀ := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      have : Finite (Multiplicative (archToricLattice ω S hS hS_fin ⧸ L₀)) :=
        inferInstanceAs (Finite (archToricLattice ω S hS hS_fin ⧸ L₀))
      cases nonempty_fintype (Multiplicative (archToricLattice ω S hS hS_fin ⧸ L₀))
      have hcard : Fintype.card (Multiplicative (archToricLattice ω S hS hS_fin ⧸ L₀)) = N₀ := by
        rw [← Nat.card_eq_fintype_card]; rfl
      have hpow : (Multiplicative.ofAdd (QuotientAddGroup.mk (s := L₀) γ)) ^ N₀ = 1 := by
        rw [← hcard]; exact pow_card_eq_one
      exact Multiplicative.ofAdd.injective hpow
    have hL₀_le : ∀ z ∈ L₀, (z : ArchToricSpace K E) ∈ Submodule.span ℤ (Set.range b) := by
      intro z hz
      refine AddSubgroup.closure_induction
        (fun _ h => by obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun _ _ ha => Submodule.neg_mem _ ha) hz
    have hN₀x : ((N₀ : ℝ) • x) ∈ Submodule.span ℤ (Set.range b) := by
      have hcoe : ((N₀ • γ : archToricLattice ω S hS hS_fin) : ArchToricSpace K E) =
          (N₀ : ℝ) • x := by
        change N₀ • x = (N₀ : ℝ) • x
        exact (Nat.cast_smul_eq_nsmul ℝ N₀ x).symm
      rw [← hcoe]
      exact hL₀_le _ hN₀γ
    have hmap : x ∈ Submodule.map
        ((N₀ : ℝ)⁻¹ • (LinearMap.id : ArchToricSpace K E →ₗ[ℝ] ArchToricSpace K E) |>.restrictScalars ℤ)
        (Submodule.span ℤ (Set.range b)) := by
      refine ⟨(N₀ : ℝ) • x, hN₀x, ?_⟩
      change (N₀ : ℝ)⁻¹ • ((N₀ : ℝ) • x) = x
      rw [smul_smul, inv_mul_cancel₀ hN₀_ne, one_smul]
    refine (Submodule.map_span_le _ _ _ |>.mpr ?_) hmap
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨n, bN⟩ := Submodule.basisOfPidOfLESpan hbScale_int hN_le
  let eqvN : N_sub ≃ₗ[ℤ] archToricLattice ω S hS hS_fin := LinearEquiv.refl ℤ _
  let bℤ : Module.Basis (Fin n) ℤ (archToricLattice ω S hS hS_fin) := bN.map eqvN
  let vℝ (k : Fin n) : ArchToricSpace K E := (bℤ k : ArchToricSpace K E)
  have hspan_vℝ : ⊤ ≤ Submodule.span ℝ (Set.range vℝ) := by
    rw [← span_archToricLattice ω S hS hS_fin]
    refine Submodule.span_le.mpr fun x hx => ?_
    let γ : archToricLattice ω S hS hS_fin := ⟨x, hx⟩
    have hrepr := bℤ.sum_repr γ
    have hx_eq : x = ∑ k : Fin n, ((bℤ.repr γ k : ℤ) : ℝ) • vℝ k := by
      have h1 := congrArg (Subtype.val : archToricLattice ω S hS hS_fin → ArchToricSpace K E) hrepr
      dsimp only [γ] at h1
      rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Int.cast_smul_eq_zsmul ℝ (bℤ.repr ⟨x, hx⟩ k) (vℝ k)).symm
    rw [hx_eq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hn_le : n ≤ Fintype.card I := by
    have : Module.Finite ℤ N_sub := Module.Finite.of_basis bN
    have : Module.Finite ℤ (Submodule.span ℤ (Set.range bScale)) :=
      Module.Finite.of_basis (Module.Basis.span hbScale_int)
    let incl : N_sub →ₗ[ℤ] Submodule.span ℤ (Set.range bScale) :=
      Submodule.inclusion hN_le
    have hincl_inj : Function.Injective incl := Submodule.inclusion_injective hN_le
    have hrank1 := LinearMap.finrank_le_finrank_of_injective hincl_inj
    have hrankN : Module.finrank ℤ N_sub = n := by
      rw [Module.finrank_eq_card_basis bN, Fintype.card_fin]
    have hrankSpan : Module.finrank ℤ (Submodule.span ℤ (Set.range bScale)) = Fintype.card I := by
      rw [Module.finrank_eq_card_basis (Module.Basis.span hbScale_int)]
    omega
  have hn_ge : Fintype.card I ≤ n := by
    have h1 : Module.finrank ℝ (ArchToricSpace K E) ≤ Fintype.card (Fin n) := by
      have htop : Module.finrank ℝ (⊤ : Submodule ℝ (ArchToricSpace K E)) ≤
          Module.finrank ℝ (Submodule.span ℝ (Set.range vℝ)) :=
        Submodule.finrank_mono hspan_vℝ
      rw [finrank_top] at htop
      refine htop.trans ((finrank_span_le_card (Set.range vℝ)).trans ?_)
      rw [Set.toFinset_card]
      exact Fintype.card_range_le vℝ
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at h1
    exact h1
  have hcard_eq : Fintype.card (Fin n) = Module.finrank ℝ (ArchToricSpace K E) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    omega
  let bℝ : Module.Basis (Fin n) ℝ (ArchToricSpace K E) :=
    basisOfTopLeSpanOfCardEqFinrank vℝ hspan_vℝ hcard_eq
  refine ⟨n, bℤ, bℝ, fun k => ?_⟩
  rw [show bℝ = basisOfTopLeSpanOfCardEqFinrank vℝ hspan_vℝ hcard_eq from rfl,
    coe_basisOfTopLeSpanOfCardEqFinrank]

/-- Continuous unitary character of `ToricGroup ω S hS / toricLattice`, represented canonically
by its `ℝ`-linear archimedean functional `lin` and discrete finite-place homomorphism `discHom`. -/
@[ext]
structure ToricChar (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) where
  lin : ArchToricSpace K E →ₗ[ℝ] ℝ
  discHom : DiscToricSpace ω S hS →+ AddCircle (1 : ℝ)
  map_lattice : ∀ γ ∈ toricLattice ω S hS hS_fin,
    (lin γ.1 : AddCircle (1 : ℝ)) + discHom γ.2 = 0

namespace ToricChar

instance (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    Zero (ToricChar ω S hS hS_fin) :=
  ⟨⟨0, 0, fun _ _ => by simp⟩⟩

instance (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    Add (ToricChar ω S hS hS_fin) :=
  ⟨fun χ₁ χ₂ =>
    ⟨χ₁.lin + χ₂.lin, χ₁.discHom + χ₂.discHom, fun γ hγ => by
      simp only [LinearMap.add_apply, AddMonoidHom.add_apply, AddCircle.coe_add]
      calc
        ((χ₁.lin γ.1 : AddCircle (1 : ℝ)) + (χ₂.lin γ.1 : AddCircle (1 : ℝ))) +
            (χ₁.discHom γ.2 + χ₂.discHom γ.2) =
          ((χ₁.lin γ.1 : AddCircle (1 : ℝ)) + χ₁.discHom γ.2) +
            ((χ₂.lin γ.1 : AddCircle (1 : ℝ)) + χ₂.discHom γ.2) := by abel
        _ = 0 := by rw [χ₁.map_lattice γ hγ, χ₂.map_lattice γ hγ, add_zero]⟩⟩

instance (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    Neg (ToricChar ω S hS hS_fin) :=
  ⟨fun χ =>
    ⟨-χ.lin, -χ.discHom, fun γ hγ => by
      simp only [LinearMap.neg_apply, AddMonoidHom.neg_apply, AddCircle.coe_neg]
      rw [← neg_add, χ.map_lattice γ hγ, neg_zero]⟩⟩

@[simp] lemma zero_lin (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    (0 : ToricChar ω S hS hS_fin).lin = 0 := rfl

@[simp] lemma zero_discHom (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    (0 : ToricChar ω S hS hS_fin).discHom = 0 := rfl

@[simp] lemma add_lin (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (χ₁ χ₂ : ToricChar ω S hS hS_fin) :
    (χ₁ + χ₂).lin = χ₁.lin + χ₂.lin := rfl

@[simp] lemma add_discHom (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (χ₁ χ₂ : ToricChar ω S hS hS_fin) :
    (χ₁ + χ₂).discHom = χ₁.discHom + χ₂.discHom := rfl

instance (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    AddCommGroup (ToricChar ω S hS hS_fin) where
  add_assoc a b c := ToricChar.ext (add_assoc a.lin b.lin c.lin) (add_assoc a.discHom b.discHom c.discHom)
  zero_add a := ToricChar.ext (zero_add a.lin) (zero_add a.discHom)
  add_zero a := ToricChar.ext (add_zero a.lin) (add_zero a.discHom)
  neg_add_cancel a := ToricChar.ext (neg_add_cancel a.lin) (neg_add_cancel a.discHom)
  add_comm a b := ToricChar.ext (add_comm a.lin b.lin) (add_comm a.discHom b.discHom)
  nsmul := nsmulRec
  zsmul := zsmulRec

end ToricChar

/-- Underlying `AddCircle (1 : ℝ)`-valued homomorphism of a `ToricChar`. -/
def toricCircleHom {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) : ToricGroup ω S hS →+ AddCircle (1 : ℝ) where
  toFun p := (χ.lin p.1 : AddCircle (1 : ℝ)) + χ.discHom p.2
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, AddCircle.coe_add]
    abel

/-- Realization of `χ : ToricChar` as an `AddChar (ToricGroup ω S hS) ℂ`. -/
def toricAddChar {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) : AddChar (ToricGroup ω S hS) ℂ where
  toFun p := (AddCircle.toCircle (toricCircleHom χ p) : ℂ)
  map_zero_eq_one' := by simp [toricCircleHom]
  map_add_eq_mul' p q := by
    change (AddCircle.toCircle (toricCircleHom χ (p + q)) : ℂ) = _
    rw [map_add, AddCircle.toCircle_add, Circle.coe_mul]

lemma continuous_toricAddChar {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) : Continuous (toricAddChar χ) := by
  change Continuous fun p : ToricGroup ω S hS =>
    (AddCircle.toCircle ((χ.lin p.1 : AddCircle (1 : ℝ)) + χ.discHom p.2) : ℂ)
  have hlin : Continuous χ.lin := χ.lin.continuous_of_finiteDimensional
  have h1 : Continuous fun p : ToricGroup ω S hS => (χ.lin p.1 : AddCircle (1 : ℝ)) :=
    QuotientAddGroup.continuous_mk.comp (hlin.comp continuous_fst)
  have h2 : Continuous fun p : ToricGroup ω S hS => χ.discHom p.2 :=
    (continuous_of_discreteTopology (f := χ.discHom)).comp continuous_snd
  exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (h1.add h2))

lemma norm_toricAddChar {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (p : ToricGroup ω S hS) :
    ‖toricAddChar χ p‖ = 1 :=
  Circle.norm_coe _

lemma toricAddChar_zero {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (p : ToricGroup ω S hS) :
    toricAddChar (0 : ToricChar ω S hS hS_fin) p = 1 := by
  change (AddCircle.toCircle (toricCircleHom (0 : ToricChar ω S hS hS_fin) p) : ℂ) = 1
  simp [toricCircleHom]

lemma toricAddChar_add {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ₁ χ₂ : ToricChar ω S hS hS_fin) (p : ToricGroup ω S hS) :
    toricAddChar (χ₁ + χ₂) p = toricAddChar χ₁ p * toricAddChar χ₂ p := by
  change (AddCircle.toCircle (toricCircleHom (χ₁ + χ₂) p) : ℂ) =
    (AddCircle.toCircle (toricCircleHom χ₁ p) : ℂ) *
      (AddCircle.toCircle (toricCircleHom χ₂ p) : ℂ)
  have hsum : toricCircleHom (χ₁ + χ₂) p = toricCircleHom χ₁ p + toricCircleHom χ₂ p := by
    dsimp only [toricCircleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ToricChar.add_lin, ToricChar.add_discHom, LinearMap.add_apply, AddMonoidHom.add_apply]
    rw [AddCircle.coe_add]
    abel
  rw [hsum, AddCircle.toCircle_add, Circle.coe_mul]

lemma toricAddChar_lattice {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (γ : toricLattice ω S hS hS_fin) :
    toricAddChar χ γ.1 = 1 := by
  change (AddCircle.toCircle ((χ.lin γ.1.1 : AddCircle (1 : ℝ)) + χ.discHom γ.1.2) : ℂ) = 1
  rw [χ.map_lattice γ.1 γ.2, AddCircle.toCircle_zero, Circle.coe_one]

lemma toricAddChar_eq_one_iff {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (p : ToricGroup ω S hS) :
    toricAddChar χ p = 1 ↔ toricCircleHom χ p = 0 := by
  constructor
  · intro h
    have hc : AddCircle.toCircle (toricCircleHom χ p) = 1 := Circle.ext h
    rw [← AddCircle.toCircle_zero] at hc
    exact AddCircle.injective_toCircle one_ne_zero hc
  · intro h
    change (AddCircle.toCircle (toricCircleHom χ p) : ℂ) = 1
    rw [h, AddCircle.toCircle_zero, Circle.coe_one]

lemma toricAddChar_ne_one_of_ne_zero {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    {χ : ToricChar ω S hS hS_fin} (hχ : χ ≠ 0) :
    ∃ p : ToricGroup ω S hS, toricAddChar χ p ≠ 1 := by
  by_contra! hall
  apply hχ
  have h0 : ∀ p : ToricGroup ω S hS, toricCircleHom χ p = 0 :=
    fun p => (toricAddChar_eq_one_iff χ p).mp (hall p)
  have hdisc : χ.discHom = 0 := by
    refine AddMonoidHom.ext fun d => ?_
    simpa [toricCircleHom] using h0 (0, d)
  have hlin : χ.lin = 0 := by
    refine LinearMap.ext fun x => ?_
    change χ.lin x = 0
    by_contra hx
    let t : ℝ := (2 * |χ.lin x|)⁻¹
    have ht_eval : χ.lin (t • x) = t * χ.lin x := by
      rw [map_smul, smul_eq_mul]
    have hcir := h0 (t • x, 0)
    dsimp only [toricCircleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hcir
    rw [map_zero, add_zero, ht_eval, AddCircle.coe_eq_zero_iff] at hcir
    obtain ⟨n, hn⟩ := hcir
    rw [zsmul_eq_mul, mul_one] at hn
    have habs : |t * χ.lin x| = 1 / 2 := by
      dsimp only [t]
      rw [abs_mul, abs_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
      have hne : |χ.lin x| ≠ 0 := abs_ne_zero.mpr hx
      field_simp [hne]
    rw [← hn] at habs
    have habs_int : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_int] at habs
    have h2 : (2 * n.natAbs : ℕ) = 1 := by
      have hmul : (2 : ℝ) * (n.natAbs : ℝ) = 1 := by linarith
      exact_mod_cast hmul
    omega
  exact ToricChar.ext hlin hdisc

/-- Any nonzero element of an additive abelian group admits a homomorphism into
`AddCircle (1 : ℝ)` taking it to a nonzero value. -/
private lemma exists_addCircleHom_ne_zero {A : Type*} [AddCommGroup A]
    {a₀ : A} (ha₀ : a₀ ≠ 0) :
    ∃ φ : A →+ AddCircle (1 : ℝ), φ a₀ ≠ 0 := by
  let Z₀ := AddSubgroup.zmultiples a₀
  by_cases htor : ∃ m : ℕ, 0 < m ∧ m • a₀ = 0
  · classical
    let m : ℕ := Nat.find htor
    have hm_spec := Nat.find_spec htor
    have hm_pos : 0 < m := hm_spec.1
    have hm_zero : m • a₀ = 0 := hm_spec.2
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm1 : m = 1 := by omega
      rw [hm1, one_nsmul] at hm_zero
      exact ha₀ hm_zero
    have hdvd : ∀ k : ℤ, k • a₀ = 0 → (m : ℤ) ∣ k := by
      intro k hk
      have hmod_pos : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by omega)
      have hmod_lt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k (by omega)
      let r : ℕ := (k % (m : ℤ)).toNat
      have hr_eq : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hmod_pos
      have hr_lt : r < m := by omega
      have hr_zero : r • a₀ = 0 := by
        have hdiv := Int.emod_add_mul_ediv k (m : ℤ)
        have h1 : (r : ℤ) • a₀ + ((m : ℤ) * (k / (m : ℤ))) • a₀ = k • a₀ := by
          rw [← add_zsmul, hr_eq, hdiv]
        have h2 : ((m : ℤ) * (k / (m : ℤ))) • a₀ = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, hm_zero, zsmul_zero]
        rw [h2, add_zero, hk, natCast_zsmul] at h1
        exact h1
      by_cases hr0 : r = 0
      · refine Int.dvd_of_emod_eq_zero ?_
        rw [← hr_eq, hr0, Nat.cast_zero]
      · exact (Nat.find_min htor hr_lt ⟨Nat.pos_of_ne_zero hr0, hr_zero⟩).elim
    have hex_k (z : Z₀) : ∃ k : ℤ, k • a₀ = z.1 := by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp z.2
      exact ⟨k, hk⟩
    choose kfn hkfn using hex_k
    have hwd : ∀ (k₁ k₂ : ℤ), k₁ • a₀ = k₂ • a₀ →
        (((k₁ : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
          (((k₂ : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      intro k₁ k₂ h12
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      have hsub : (k₁ - k₂) • a₀ = 0 := by
        rw [sub_zsmul, h12]
        abel
      obtain ⟨q, hq⟩ := hdvd (k₁ - k₂) hsub
      refine ⟨q, ?_⟩
      rw [zsmul_eq_mul, mul_one]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hcast : ((k₁ : ℝ) - (k₂ : ℝ)) = (m : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      rw [← sub_div, hcast, mul_div_cancel_left₀ _ hm_ne]
    let g : Z₀ →+ AddCircle (1 : ℝ) :=
      { toFun := fun z => (((kfn z : ℝ) / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))
        map_zero' := by
          have h0 : kfn 0 • a₀ = (0 : ℤ) • a₀ := by rw [hkfn 0, zero_zsmul]; rfl
          simpa using hwd (kfn 0) 0 h0
        map_add' := fun z₁ z₂ => by
          have hadd : kfn (z₁ + z₂) • a₀ = (kfn z₁ + kfn z₂) • a₀ := by
            rw [hkfn (z₁ + z₂), add_zsmul, hkfn z₁, hkfn z₂]; rfl
          rw [hwd (kfn (z₁ + z₂)) (kfn z₁ + kfn z₂) hadd]
          push_cast
          rw [add_div, AddCircle.coe_add] }
    obtain ⟨φ, hφ⟩ := Module.Baer.extension_property_addMonoidHom baer_int_addCircle
      Z₀.subtype Subtype.val_injective g
    refine ⟨φ, ?_⟩
    have happ : φ a₀ = g ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ :=
      congrArg (fun f : Z₀ →+ AddCircle (1 : ℝ) => f ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩) hφ
    rw [happ]
    have hg1 : g ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ =
        (((1 : ℤ) : ℝ) / (m : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 : kfn ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ • a₀ = (1 : ℤ) • a₀ := by
        rw [hkfn, one_zsmul]
      exact hwd _ 1 h1
    rw [hg1, Int.cast_one]
    intro h0
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    rw [zsmul_eq_mul, mul_one] at hn
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hmul : (n : ℝ) * (m : ℝ) = 1 := by
      rw [hn, one_div_mul_cancel hm_ne]
    have hint : n * (m : ℤ) = 1 := by exact_mod_cast hmul
    have hdvd1 : (m : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have hle1 : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
    omega
  · push Not at htor
    have hinj : ∀ (k₁ k₂ : ℤ), k₁ • a₀ = k₂ • a₀ → k₁ = k₂ := by
      intro k₁ k₂ h12
      by_contra hne
      have hsub : (k₁ - k₂) • a₀ = 0 := by
        rw [sub_zsmul, h12]
        abel
      let r : ℕ := (k₁ - k₂).natAbs
      have hr_pos : 0 < r := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      have hr_zero : r • a₀ = 0 := by
        rcases Int.natAbs_eq (k₁ - k₂) with hpos | hneg
        · have hcast : k₁ - k₂ = (r : ℤ) := hpos
          rw [hcast, natCast_zsmul] at hsub
          exact hsub
        · have hcast : k₁ - k₂ = -(r : ℤ) := hneg
          rw [hcast, neg_zsmul, neg_eq_zero, natCast_zsmul] at hsub
          exact hsub
      exact htor r hr_pos hr_zero
    have hex_k (z : Z₀) : ∃ k : ℤ, k • a₀ = z.1 :=
      AddSubgroup.mem_zmultiples_iff.mp z.2
    choose kfn hkfn using hex_k
    let g : Z₀ →+ AddCircle (1 : ℝ) :=
      { toFun := fun z => (((kfn z : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
        map_zero' := by
          have h0 : kfn 0 = 0 := hinj _ 0 (by rw [hkfn 0, zero_zsmul]; rfl)
          simp [h0]
        map_add' := fun z₁ z₂ => by
          have hadd : kfn (z₁ + z₂) = kfn z₁ + kfn z₂ :=
            hinj _ _ (by rw [hkfn (z₁ + z₂), add_zsmul, hkfn z₁, hkfn z₂]; rfl)
          rw [hadd]
          push_cast
          rw [add_div, AddCircle.coe_add] }
    obtain ⟨φ, hφ⟩ := Module.Baer.extension_property_addMonoidHom baer_int_addCircle
      Z₀.subtype Subtype.val_injective g
    refine ⟨φ, ?_⟩
    have happ : φ a₀ = g ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ :=
      congrArg (fun f : Z₀ →+ AddCircle (1 : ℝ) => f ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩) hφ
    rw [happ]
    have hk1 : kfn ⟨a₀, AddSubgroup.mem_zmultiples a₀⟩ = 1 :=
      hinj _ 1 (by rw [hkfn, one_zsmul])
    dsimp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hk1, Int.cast_one]
    intro h0
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : (2 * n : ℤ) = 1 := by
      have hmul : (2 : ℝ) * (n : ℝ) = 1 := by linarith
      exact_mod_cast hmul
    omega

/-- Point separation of `ToricGroup ω S hS ⧸ toricLattice` by `ToricChar`. -/
lemma toricChar_separates (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (p : ToricGroup ω S hS)
    (hall : ∀ χ : ToricChar ω S hS hS_fin, toricAddChar χ p = 1) :
    p ∈ toricLattice ω S hS hS_fin := by
  by_contra hp_not
  let Γ_D : AddSubgroup (DiscToricSpace ω S hS) :=
    (toricLattice ω S hS hS_fin).map (AddMonoidHom.snd (ArchToricSpace K E) (DiscToricSpace ω S hS))
  by_cases hd_mem : p.2 ∈ Γ_D
  · obtain ⟨γ₀, hγ₀_mem, hγ₀_snd⟩ := AddSubgroup.mem_map.mp hd_mem
    change γ₀.2 = p.2 at hγ₀_snd
    let y_V : ArchToricSpace K E := p.1 - γ₀.1
    have hp_eq : p = γ₀ + (y_V, 0) :=
      Prod.ext (by change p.1 = γ₀.1 + (p.1 - γ₀.1); abel)
        (by change p.2 = γ₀.2 + 0; rw [add_zero]; exact hγ₀_snd.symm)
    have hy_not : y_V ∉ archToricLattice ω S hS hS_fin := by
      intro hy_in
      apply hp_not
      rw [hp_eq]
      exact (toricLattice ω S hS hS_fin).add_mem hγ₀_mem hy_in
    obtain ⟨n, bℤ, bℝ, hb_eq⟩ := exists_archToricLattice_intBasis ω S hS hS_fin
    have hex_nonint : ∃ k : Fin n, ∀ m : ℤ, (m : ℝ) ≠ bℝ.repr y_V k := by
      by_contra! hall_int
      choose mfn hmfn using hall_int
      apply hy_not
      let γ_y : archToricLattice ω S hS hS_fin := ∑ k : Fin n, mfn k • bℤ k
      have hval : γ_y.1 = y_V := by
        conv_rhs => rw [← bℝ.sum_repr y_V]
        change (∑ k : Fin n, mfn k • bℤ k : archToricLattice ω S hS hS_fin).1 =
          ∑ k : Fin n, bℝ.repr y_V k • bℝ k
        have hcoe : (∑ k : Fin n, mfn k • bℤ k : archToricLattice ω S hS hS_fin).1 =
            ∑ k : Fin n, mfn k • (bℤ k : ArchToricSpace K E) := by simp
        rw [hcoe]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hmfn k, hb_eq k, Int.cast_smul_eq_zsmul]
      rw [← hval]
      exact γ_y.2
    obtain ⟨k₀, hk₀⟩ := hex_nonint
    let ℓ : ArchToricSpace K E →ₗ[ℝ] ℝ := bℝ.coord k₀
    have hℓ_lat : ∀ x ∈ archToricLattice ω S hS hS_fin, (ℓ x : AddCircle (1 : ℝ)) = 0 := by
      intro x hx
      let γ_x : archToricLattice ω S hS hS_fin := ⟨x, hx⟩
      have hx_sum : x = ∑ k : Fin n, ((bℤ.repr γ_x k : ℤ) : ℝ) • bℝ k := by
        have h1 := congrArg (Subtype.val : archToricLattice ω S hS hS_fin → ArchToricSpace K E)
          (bℤ.sum_repr γ_x)
        dsimp only [γ_x] at h1
        rw [← h1]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb_eq k, Int.cast_smul_eq_zsmul]
      have hℓx : ℓ x = (bℤ.repr γ_x k₀ : ℝ) := by
        dsimp only [ℓ]
        rw [Module.Basis.coord_apply, hx_sum, map_sum]
        simp [Finsupp.single_apply]
      rw [hℓx, AddCircle.coe_eq_zero_iff]
      exact ⟨bℤ.repr γ_x k₀, by rw [zsmul_eq_mul, mul_one]⟩
    have hex_v (d : Γ_D) : ∃ v : ArchToricSpace K E, (v, d.1) ∈ toricLattice ω S hS hS_fin := by
      obtain ⟨γ, hγ_in, hγ_d⟩ := AddSubgroup.mem_map.mp d.2
      change γ.2 = d.1 at hγ_d
      exact ⟨γ.1, by rw [← hγ_d, Prod.eta]; exact hγ_in⟩
    choose vfn hvfn using hex_v
    have hvfn_wd : ∀ (d : DiscToricSpace ω S hS) (v₁ v₂ : ArchToricSpace K E),
        (v₁, d) ∈ toricLattice ω S hS hS_fin →
        (v₂, d) ∈ toricLattice ω S hS hS_fin →
        (ℓ v₁ : AddCircle (1 : ℝ)) = (ℓ v₂ : AddCircle (1 : ℝ)) := by
      intro d v₁ v₂ h1 h2
      have hsub : (v₁ - v₂, (0 : DiscToricSpace ω S hS)) ∈ toricLattice ω S hS hS_fin := by
        have hd := (toricLattice ω S hS hS_fin).sub_mem h1 h2
        simpa using hd
      have h0 := hℓ_lat (v₁ - v₂) hsub
      rwa [map_sub, AddCircle.coe_sub, sub_eq_zero] at h0
    let α₀ : Γ_D →+ AddCircle (1 : ℝ) :=
      { toFun := fun d => -(ℓ (vfn d) : AddCircle (1 : ℝ))
        map_zero' := by
          have h0 := hvfn_wd 0 (vfn 0) 0 (hvfn 0) (toricLattice ω S hS hS_fin).zero_mem
          simp [h0]
        map_add' := fun d₁ d₂ => by
          have hadd := hvfn_wd (d₁.1 + d₂.1) (vfn (d₁ + d₂)) (vfn d₁ + vfn d₂)
            (hvfn (d₁ + d₂))
            (by simpa using (toricLattice ω S hS hS_fin).add_mem (hvfn d₁) (hvfn d₂))
          rw [hadd, map_add, AddCircle.coe_add, neg_add] }
    obtain ⟨discHom, hdiscHom⟩ := Module.Baer.extension_property_addMonoidHom baer_int_addCircle
      Γ_D.subtype Subtype.val_injective α₀
    let χ : ToricChar ω S hS hS_fin :=
      { lin := ℓ
        discHom := discHom
        map_lattice := fun γ hγ => by
          have hd_in : γ.2 ∈ Γ_D := AddSubgroup.mem_map.mpr ⟨γ, hγ, rfl⟩
          have happ : discHom γ.2 = α₀ ⟨γ.2, hd_in⟩ :=
            congrArg (fun f : Γ_D →+ AddCircle (1 : ℝ) => f ⟨γ.2, hd_in⟩) hdiscHom
          rw [happ]
          dsimp only [α₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [hvfn_wd γ.2 (vfn ⟨γ.2, hd_in⟩) γ.1 (hvfn ⟨γ.2, hd_in⟩) hγ, add_neg_cancel] }
    have hχp := hall χ
    rw [hp_eq, AddChar.map_add_eq_mul, toricAddChar_lattice χ ⟨γ₀, hγ₀_mem⟩, one_mul,
      toricAddChar_eq_one_iff] at hχp
    dsimp only [toricCircleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, χ] at hχp
    rw [map_zero, add_zero, AddCircle.coe_eq_zero_iff] at hχp
    obtain ⟨m, hm⟩ := hχp
    rw [zsmul_eq_mul, mul_one] at hm
    exact hk₀ m hm
  · let q₀ : DiscToricSpace ω S hS ⧸ Γ_D := QuotientAddGroup.mk p.2
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      exact hd_mem ((QuotientAddGroup.eq_zero_iff p.2).mp h0)
    obtain ⟨φ, hφ⟩ := exists_addCircleHom_ne_zero hq₀_ne
    let χ : ToricChar ω S hS hS_fin :=
      { lin := 0
        discHom := φ.comp (QuotientAddGroup.mk' Γ_D)
        map_lattice := fun γ hγ => by
          simp only [LinearMap.zero_apply, AddCircle.coe_zero, zero_add, AddMonoidHom.comp_apply,
            QuotientAddGroup.mk'_apply]
          have h0 : (QuotientAddGroup.mk (s := Γ_D) γ.2) = 0 :=
            (QuotientAddGroup.eq_zero_iff γ.2).mpr (AddSubgroup.mem_map.mpr ⟨γ, hγ, rfl⟩)
          rw [h0, map_zero] }
    have hχp := (toricAddChar_eq_one_iff χ p).mp (hall χ)
    dsimp only [toricCircleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, χ] at hχp
    simp only [LinearMap.zero_apply, AddCircle.coe_zero, zero_add, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply] at hχp
    exact hφ hχp

/-- Chosen integer-lattice rank `dim_ℝ V_T` for `ToricChar` coordinates. -/
def toricArchRank (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) : ℕ :=
  (exists_archToricLattice_intBasis ω S hS hS_fin).choose

/-- Chosen `ℝ`-basis of `ArchToricSpace K E` lying in `archToricLattice`. -/
def toricArchBasis (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    Module.Basis (Fin (toricArchRank ω S hS hS_fin)) ℝ (ArchToricSpace K E) :=
  (exists_archToricLattice_intBasis ω S hS hS_fin).choose_spec.choose_spec.choose

lemma toricArchBasis_mem_lattice (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    (k : Fin (toricArchRank ω S hS hS_fin)) :
    (toricArchBasis ω S hS hS_fin k, (0 : DiscToricSpace ω S hS)) ∈
      toricLattice ω S hS hS_fin := by
  have heq : toricArchBasis ω S hS hS_fin k =
      (((exists_archToricLattice_intBasis ω S hS hS_fin).choose_spec.choose k :
        archToricLattice ω S hS hS_fin) : ArchToricSpace K E) :=
    (exists_archToricLattice_intBasis ω S hS hS_fin).choose_spec.choose_spec.choose_spec k
  change toricArchBasis ω S hS hS_fin k ∈ archToricLattice ω S hS hS_fin
  rw [heq]
  exact ((exists_archToricLattice_intBasis ω S hS hS_fin).choose_spec.choose k).2

lemma exists_int_lin_toricArchBasis {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (k : Fin (toricArchRank ω S hS hS_fin)) :
    ∃ n : ℤ, (n : ℝ) = χ.lin (toricArchBasis ω S hS hS_fin k) := by
  have hlat := χ.map_lattice _ (toricArchBasis_mem_lattice ω S hS hS_fin k)
  rw [map_zero, add_zero, AddCircle.coe_eq_zero_iff] at hlat
  obtain ⟨n, hn⟩ := hlat
  rw [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, hn⟩

/-- Integer-lattice coordinate homomorphism `ToricChar →+ (Fin r_T → ℤ)` evaluating `χ.lin` on
`toricArchBasis`. -/
def toricCharCoord (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ToricChar ω S hS hS_fin →+ (Fin (toricArchRank ω S hS hS_fin) → ℤ) where
  toFun χ k := (exists_int_lin_toricArchBasis χ k).choose
  map_zero' := by
    funext k
    change (exists_int_lin_toricArchBasis (0 : ToricChar ω S hS hS_fin) k).choose = (0 : ℤ)
    have h := (exists_int_lin_toricArchBasis (0 : ToricChar ω S hS hS_fin) k).choose_spec
    simp only [ToricChar.zero_lin, LinearMap.zero_apply] at h
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_zero]
    exact h
  map_add' χ₁ χ₂ := by
    funext k
    change (exists_int_lin_toricArchBasis (χ₁ + χ₂) k).choose =
      (exists_int_lin_toricArchBasis χ₁ k).choose + (exists_int_lin_toricArchBasis χ₂ k).choose
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [(exists_int_lin_toricArchBasis (χ₁ + χ₂) k).choose_spec,
      (exists_int_lin_toricArchBasis χ₁ k).choose_spec,
      (exists_int_lin_toricArchBasis χ₂ k).choose_spec]
    rfl

lemma toricCharCoord_cast {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (k : Fin (toricArchRank ω S hS hS_fin)) :
    ((toricCharCoord ω S hS hS_fin χ k : ℤ) : ℝ) =
      χ.lin (toricArchBasis ω S hS hS_fin k) :=
  (exists_int_lin_toricArchBasis χ k).choose_spec

lemma lin_eq_sum_toricCharCoord {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (x : ArchToricSpace K E) :
    χ.lin x = ∑ k : Fin (toricArchRank ω S hS hS_fin),
      (toricCharCoord ω S hS hS_fin χ k : ℝ) *
        (toricArchBasis ω S hS hS_fin).repr x k := by
  conv_lhs => rw [← (toricArchBasis ω S hS hS_fin).sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, ← toricCharCoord_cast, mul_comm]

/-- Finiteness of `ker(toricCharCoord)` (characters of `G_T / Γ_T` trivial on `V_T`). -/
lemma finite_ker_toricCharCoord (ω : Module.Basis ι K E) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite) :
    ((toricCharCoord ω S hS hS_fin).ker : Set (ToricChar ω S hS hS_fin)).Finite := by
  let Γ_D : AddSubgroup (DiscToricSpace ω S hS) :=
    (toricLattice ω S hS hS_fin).map
      (AddMonoidHom.snd (ArchToricSpace K E) (DiscToricSpace ω S hS))
  let Q_D := DiscToricSpace ω S hS ⧸ Γ_D
  have : DiscreteTopology Q_D :=
    discreteTopology_iff_forall_isOpen.mpr fun U =>
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.mp (isOpen_discrete _)
  let desc : ToricGroup ω S hS ⧸ toricLattice ω S hS hS_fin → Q_D :=
    Quotient.lift (fun p : ToricGroup ω S hS => QuotientAddGroup.mk (s := Γ_D) p.2) fun a b hab => by
      have hmem : -a + b ∈ toricLattice ω S hS hS_fin := QuotientAddGroup.leftRel_apply.mp hab
      apply QuotientAddGroup.eq.mpr
      exact AddSubgroup.mem_map.mpr ⟨-a + b, hmem, rfl⟩
  have hdesc_cont : Continuous desc :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
      (QuotientAddGroup.continuous_mk.comp continuous_snd)
  have hdesc_surj : Function.Surjective desc := by
    intro q
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk (0, d), rfl⟩
  have : CompactSpace Q_D :=
    ⟨Set.range_eq_univ.mpr hdesc_surj ▸ isCompact_range hdesc_cont⟩
  have : Finite Q_D := finite_of_compact_of_discrete
  cases nonempty_fintype Q_D
  let M : ℕ := Fintype.card Q_D
  have hM_pos : 0 < M := Fintype.card_pos_iff.mpr ⟨0⟩
  let TorM : Set (AddCircle (1 : ℝ)) := {z | M • z = 0}
  have hTorM_fin : TorM.Finite := by
    refine ((Finset.range M).image
      (fun j : ℕ => (((j : ℝ) / (M : ℝ) : ℝ) : AddCircle (1 : ℝ)))).finite_toSet.subset ?_
    intro z hz
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = z := QuotientAddGroup.mk_surjective z
    have hfr : ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
      rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨⌊r⌋, ?_⟩
      rw [zsmul_eq_mul, mul_one, Int.fract]
      ring
    rw [← hfr] at hz ⊢
    change M • ((Int.fract r : ℝ) : AddCircle (1 : ℝ)) = 0 at hz
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
    have hk_nonneg : 0 ≤ (k : ℝ) := by
      rw [hk]; exact mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg r)
    have hk_lt : (k : ℝ) < (M : ℝ) := by
      rw [hk]
      exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM_pos) (Int.fract_lt_one r)
    have hk_int_nonneg : 0 ≤ k := by exact_mod_cast hk_nonneg
    let j : ℕ := k.toNat
    have hj_cast : (j : ℝ) = (k : ℝ) := by
      have h1 : (j : ℤ) = k := Int.toNat_of_nonneg hk_int_nonneg
      exact_mod_cast h1
    have hj_lt : j < M := by
      have h1 : (j : ℝ) < (M : ℝ) := by rwa [hj_cast]
      exact_mod_cast h1
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hfr_eq : Int.fract r = (j : ℝ) / (M : ℝ) := by
      rw [hj_cast, hk, mul_div_cancel_left₀ _ hM_ne]
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨j, hj_lt, by rw [hfr_eq]⟩
  have : Finite TorM := hTorM_fin.to_subtype
  have hker_lin : ∀ χ ∈ (toricCharCoord ω S hS hS_fin).ker, χ.lin = 0 := by
    intro χ hχ
    refine LinearMap.ext fun x => ?_
    change χ.lin x = 0
    rw [lin_eq_sum_toricCharCoord χ x]
    have h0 : toricCharCoord ω S hS hS_fin χ = 0 := hχ
    simp [h0]
  let enc (χ : (toricCharCoord ω S hS hS_fin).ker) : Q_D → TorM := fun q =>
    ⟨Quotient.liftOn' q χ.1.discHom (fun d₁ d₂ hd => by
      have hmem : -d₁ + d₂ ∈ Γ_D := QuotientAddGroup.leftRel_apply.mp hd
      obtain ⟨γ, hγ_in, hγ_snd⟩ := AddSubgroup.mem_map.mp hmem
      change γ.2 = -d₁ + d₂ at hγ_snd
      have hlat := χ.1.map_lattice γ hγ_in
      rw [hker_lin χ.1 χ.2, LinearMap.zero_apply, AddCircle.coe_zero, zero_add, hγ_snd] at hlat
      rw [map_add, map_neg] at hlat
      exact neg_add_eq_zero.mp hlat),
    by
      obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective q
      change M • χ.1.discHom d = 0
      have hMq : M • (QuotientAddGroup.mk (s := Γ_D) d) = 0 := by
        have : Finite (Multiplicative Q_D) := inferInstanceAs (Finite Q_D)
        cases nonempty_fintype (Multiplicative Q_D)
        have hcard : Fintype.card (Multiplicative Q_D) = M :=
          Fintype.card_congr Multiplicative.ofAdd.symm
        have hpow : (Multiplicative.ofAdd (QuotientAddGroup.mk (s := Γ_D) d)) ^ M = 1 := by
          rw [← hcard]; exact pow_card_eq_one
        exact Multiplicative.ofAdd.injective hpow
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hMq
      obtain ⟨γ, hγ_in, hγ_snd⟩ := AddSubgroup.mem_map.mp hMq
      change γ.2 = M • d at hγ_snd
      have hlat := χ.1.map_lattice γ hγ_in
      rw [hker_lin χ.1 χ.2, LinearMap.zero_apply, AddCircle.coe_zero, zero_add, hγ_snd,
        map_nsmul] at hlat
      exact hlat⟩
  have henc_inj : Function.Injective enc := by
    intro χ₁ χ₂ h
    apply Subtype.ext
    refine ToricChar.ext ((hker_lin χ₁.1 χ₁.2).trans (hker_lin χ₂.1 χ₂.2).symm) ?_
    refine AddMonoidHom.ext fun d => ?_
    exact congrArg Subtype.val (congrFun h (QuotientAddGroup.mk (s := Γ_D) d))
  have : Finite (toricCharCoord ω S hS hS_fin).ker := Finite.of_injective enc henc_inj
  exact Set.toFinite _

/-- Extend a punctured-fiber vector by `0` at `archBasepoint K E v`. -/
def extendZeroBase {v : InfinitePlace K} (f : RemInfFiber K E v → ℝ)
    (w : InfFiber K E v) : ℝ :=
  if h : w = archBasepoint K E v then 0 else f ⟨w, h⟩

omit [IsGalois K E] in
lemma extendZeroBase_basepoint {v : InfinitePlace K} (f : RemInfFiber K E v → ℝ) :
    extendZeroBase f (archBasepoint K E v) = 0 := by
  change (if h : archBasepoint K E v = archBasepoint K E v then 0 else _) = 0
  split_ifs with h
  · rfl
  · exact (h rfl).elim

omit [IsGalois K E] in
lemma extendZeroBase_ne {v : InfinitePlace K} (f : RemInfFiber K E v → ℝ)
    {w : InfFiber K E v} (hw : w ≠ archBasepoint K E v) :
    extendZeroBase f w = f ⟨w, hw⟩ := by
  change (if h : w = archBasepoint K E v then 0 else f ⟨w, h⟩) = f ⟨w, hw⟩
  split_ifs with h
  · exact (hw h).elim
  · rfl

omit [IsGalois K E] in
lemma sum_extendZeroBase {v : InfinitePlace K} (f : RemInfFiber K E v → ℝ) :
    ∑ w : InfFiber K E v, extendZeroBase f w = ∑ u : RemInfFiber K E v, f u := by
  let w₀ := archBasepoint K E v
  have hdiff : ∑ w : InfFiber K E v, (extendZeroBase f w - extendZeroSum f w) =
      extendZeroBase f w₀ - extendZeroSum f w₀ := by
    refine Finset.sum_eq_single w₀ (fun w _ hw => ?_) (fun h => (h (mem_univ w₀)).elim)
    rw [extendZeroBase_ne f hw, extendZeroSum_ne f hw, sub_self]
  rw [Finset.sum_sub_distrib, sum_extendZeroSum, sub_zero, extendZeroBase_basepoint,
    extendZeroSum_basepoint, zero_sub, neg_neg] at hdiff
  exact hdiff

/-- Explicit fiber-zero-sum archimedean frequency `InfinitePlace E → ℝ` attached to `χ`. -/
def toricArchFreq {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (w : InfinitePlace E) : ℝ :=
  let v := w.comap (algebraMap K E)
  let lam (u : RemInfFiber K E v) : ℝ :=
    2 * Real.pi * χ.lin (Pi.single v (Pi.single u 1))
  (((Place.inf w).deg : ℝ))⁻¹ *
    (extendZeroBase lam ⟨w, rfl⟩ -
      (1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u : RemInfFiber K E v, lam u)

lemma sum_deg_toricArchFreq_fiber {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (v : InfinitePlace K) :
    ∑ w : InfFiber K E v,
      ((Place.inf w.1).deg : ℝ) * toricArchFreq χ w.1 = 0 := by
  let lam (u : RemInfFiber K E v) : ℝ :=
    2 * Real.pi * χ.lin (Pi.single v (Pi.single u 1))
  have hterm (w : InfFiber K E v) :
      ((Place.inf w.1).deg : ℝ) * toricArchFreq χ w.1 =
        extendZeroBase lam w -
          (1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u : RemInfFiber K E v, lam u := by
    rcases w with ⟨w₀, rfl⟩
    unfold toricArchFreq
    dsimp only
    have hd : ((Place.inf w₀).deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Place.inf w₀).deg_pos.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, sum_extendZeroBase lam, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  set N : ℝ := (Fintype.card (InfFiber K E v) : ℝ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, one_div, mul_inv_cancel₀ hN, one_mul, sub_self]

lemma sum_toricArchFreq_fiber {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (v : InfinitePlace K) :
    ∑ w : InfFiber K E v, toricArchFreq χ w.1 = 0 := by
  have hsum := sum_deg_toricArchFreq_fiber χ v
  have hconst : (∑ w : InfFiber K E v, ((Place.inf w.1).deg : ℝ) * toricArchFreq χ w.1) =
      ((Place.inf (archBasepoint K E v).1).deg : ℝ) *
        ∑ w : InfFiber K E v, toricArchFreq χ w.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [deg_eq_of_infFiber w (archBasepoint K E v)]
  rw [hconst] at hsum
  have hd : ((Place.inf (archBasepoint K E v).1).deg : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.inf (archBasepoint K E v).1).deg_pos.ne'
  exact (mul_eq_zero.mp hsum).resolve_left hd

lemma sum_deg_toricArchFreq {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) :
    ∑ w : InfinitePlace E, ((Place.inf w).deg : ℝ) * toricArchFreq χ w = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : InfinitePlace E => w.comap (algebraMap K E))
    (fun _ _ => mem_univ _)]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← sum_deg_toricArchFreq_fiber χ v]
  refine Finset.sum_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2⟩ : InfFiber K E v))
    (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun w _ => ⟨w.1, Finset.mem_filter.mpr ⟨mem_univ _, w.2⟩, Subtype.ext rfl⟩)
    (fun _ _ => rfl)

lemma two_pi_lin_eq_sum_toricArchFreq {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (x : ArchToricSpace K E) :
    2 * Real.pi * χ.lin x =
      ∑ v : InfinitePlace K, ∑ w : InfFiber K E v,
        ((Place.inf w.1).deg : ℝ) * toricArchFreq χ w.1 * extendZeroSum (x v) w := by
  classical
  have hx_decomp : x = ∑ v : InfinitePlace K, ∑ u : RemInfFiber K E v,
      (x v u) • Pi.single v (Pi.single u (1 : ℝ)) := by
    funext v u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single v
      (fun v' _ hv' => by
        refine Finset.sum_eq_zero fun u' _ => ?_
        rw [Pi.single_eq_of_ne (Ne.symm hv'), Pi.zero_apply, mul_zero])
      (fun h => (h (mem_univ v)).elim)]
    rw [Finset.sum_eq_single u
      (fun u' _ hu' => by
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hu'), mul_zero])
      (fun h => (h (mem_univ u)).elim)]
    rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
  conv_lhs => rw [hx_decomp]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_sum, Finset.mul_sum]
  let lam (u : RemInfFiber K E v) : ℝ :=
    2 * Real.pi * χ.lin (Pi.single v (Pi.single u 1))
  have hlhs : (∑ u : RemInfFiber K E v, 2 * Real.pi * χ.lin ((x v u) • Pi.single v (Pi.single u 1))) =
      ∑ u : RemInfFiber K E v, lam u * x v u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, smul_eq_mul]
    dsimp only [lam]
    ring
  rw [hlhs]
  have hterm (w : InfFiber K E v) :
      ((Place.inf w.1).deg : ℝ) * toricArchFreq χ w.1 * extendZeroSum (x v) w =
        extendZeroBase (fun u => lam u * x v u) w -
          ((1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u : RemInfFiber K E v, lam u) *
            extendZeroSum (x v) w := by
    have h1 : ((Place.inf w.1).deg : ℝ) * toricArchFreq χ w.1 =
        extendZeroBase lam w -
          (1 / (Fintype.card (InfFiber K E v) : ℝ)) * ∑ u : RemInfFiber K E v, lam u := by
      rcases w with ⟨w₀, rfl⟩
      unfold toricArchFreq
      dsimp only
      have hd : ((Place.inf w₀).deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Place.inf w₀).deg_pos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    rw [h1, sub_mul]
    congr 1
    by_cases hw : w = archBasepoint K E v
    · subst hw
      rw [extendZeroBase_basepoint, extendZeroBase_basepoint, zero_mul]
    · rw [extendZeroBase_ne _ hw, extendZeroBase_ne _ hw, extendZeroSum_ne (x v) hw]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, sum_extendZeroBase (fun u => lam u * x v u),
    ← Finset.mul_sum, sum_extendZeroSum, mul_zero, sub_zero]

/-- Explicit archimedean evaluation of `toricAddChar χ (x, 0)` as a product over `InfinitePlace K`. -/
lemma toricAddChar_arch_eq_prod {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) (x : ArchToricSpace K E) :
    toricAddChar χ (x, 0) =
      ∏ v : InfinitePlace K,
        Complex.exp (Complex.I *
          (∑ w : InfFiber K E v,
            ((Place.inf w.1).deg : ℝ) * toricArchFreq χ w.1 * extendZeroSum (x v) w : ℝ)) := by
  change (AddCircle.toCircle ((χ.lin x : AddCircle (1 : ℝ)) + χ.discHom 0) : ℂ) = _
  rw [map_zero, add_zero, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    two_pi_lin_eq_sum_toricArchFreq χ x]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_comm _ Complex.I, Finset.mul_sum]

/-- Canonical lift of `χ : ToricChar ω S hS hS_fin` to `SphericalGrossenchar E`. -/
def toSphericalGrossenchar {ω : Module.Basis ι K E} {S : Set (Place K)}
    {hS : badBasisPlaces ω ⊆ S} {hS_fin : S.Finite}
    (χ : ToricChar ω S hS hS_fin) : SphericalGrossenchar E where
  toHom :=
    { toFun := fun t => toricAddChar χ (ideleToToric ω S hS hS_fin t)
      map_one' := by rw [ideleToToric_one, AddChar.map_zero_eq_one]
      map_mul' := fun s t => by rw [ideleToToric_mul, AddChar.map_add_eq_mul] }
  continuous_toHom := (continuous_toricAddChar χ).comp (continuous_ideleToToric ω S hS hS_fin)
  norm_eq_one _ := norm_toricAddChar χ _
  map_diag α := by
    have hmem : ideleToToric ω S hS hS_fin (Idele.diag α) ∈ toricLattice ω S hS hS_fin := by
      rw [mem_toricLattice_iff]
      exact ⟨QuotientGroup.mk α, rfl⟩
    exact toricAddChar_lattice χ ⟨_, hmem⟩
  archFreq := toricArchFreq χ
  sum_deg_archFreq := sum_deg_toricArchFreq χ
  apply_single_inf w z := by
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    have hdisc0 : discToricProj ω S hS hS_fin (Idele.single (.inf w) z) = 0 := by
      ext v
      rw [discToricProj_apply, DFinsupp.zero_apply]
      apply Additive.toMul.injective
      have hone : (fun u : Place.Above (algebraMap K E) (.fin v) =>
          Idele.single (.inf w) z u.1) = 1 := by
        funext ⟨p, hp⟩
        have hne : p ≠ .inf w := by
          rintro rfl
          exact Place.not_isInf_fin v (hp ▸ (Place.isInf_comap (algebraMap K E)
            (.inf w)).mpr (Place.isInf_inf w))
        change Idele.single (.inf w) z p = 1
        exact Idele.single_ne hne z
      change QuotientGroup.mk (s := localToricKer ω S hS v)
        (fun u : Place.Above (algebraMap K E) (.fin v) => Idele.single (.inf w) z u.1) = 1
      rw [hone]
      simp
    have htoric : ideleToToric ω S hS hS_fin (Idele.single (.inf w) z) =
        (archToricLog (K := K) (E := E) (Idele.single (.inf w) z), 0) :=
      Prod.ext rfl hdisc0
    rw [htoric, toricAddChar_arch_eq_prod]
    let v₀ := w.comap (algebraMap K E)
    have hprod_single : (∏ v : InfinitePlace K,
        Complex.exp (Complex.I *
          (∑ u : InfFiber K E v,
            ((Place.inf u.1).deg : ℝ) * toricArchFreq χ u.1 *
              extendZeroSum (archToricLog (K := K) (E := E) (Idele.single (.inf w) z) v) u : ℝ))) =
        Complex.exp (Complex.I *
          (∑ u : InfFiber K E v₀,
            ((Place.inf u.1).deg : ℝ) * toricArchFreq χ u.1 *
              extendZeroSum (archToricLog (K := K) (E := E) (Idele.single (.inf w) z) v₀) u : ℝ)) := by
      refine Finset.prod_eq_single v₀ (fun v _ hv => ?_) (fun h => (h (mem_univ v₀)).elim)
      have hlog0 : archToricLog (K := K) (E := E) (Idele.single (.inf w) z) v = 0 := by
        ext u
        dsimp only [archToricLog, Pi.zero_apply]
        have h1 (u' : InfFiber K E v) :
            Real.log ‖(Idele.single (.inf w) z (.inf u'.1) : (Place.inf u'.1).Completion)‖ = 0 := by
          have hne : Place.inf u'.1 ≠ Place.inf w := by
            intro heq
            cases Place.inf.inj heq
            exact hv u'.2.symm
          rw [Idele.single_ne hne, Units.val_one, norm_one, Real.log_one]
        simp_rw [h1]
        simp
      rw [hlog0]
      have hsum0 : (∑ u : InfFiber K E v,
          ((Place.inf u.1).deg : ℝ) * toricArchFreq χ u.1 * extendZeroSum (0 : ArchToricFiber K E v) u) = 0 := by
        simp
      rw [hsum0]
      simp
    rw [hprod_single]
    simp_rw [extendZeroSum_archToricLog]
    set avg : ℝ := (1 / (Fintype.card (InfFiber K E v₀) : ℝ)) *
      ∑ w' : InfFiber K E v₀,
        Real.log ‖(Idele.single (.inf w) z (.inf w'.1) : (Place.inf w'.1).Completion)‖
    have hsum_v₀ : (∑ u : InfFiber K E v₀,
        ((Place.inf u.1).deg : ℝ) * toricArchFreq χ u.1 *
          (Real.log ‖(Idele.single (.inf w) z (.inf u.1) : (Place.inf u.1).Completion)‖ - avg)) =
        ((Place.inf w).deg : ℝ) * toricArchFreq χ w * Real.log ‖(z : (Place.inf w).Completion)‖ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_deg_toricArchFreq_fiber χ v₀,
        zero_mul, sub_zero]
      let w_fib : InfFiber K E v₀ := ⟨w, rfl⟩
      rw [Finset.sum_eq_single w_fib]
      · change ((Place.inf w).deg : ℝ) * toricArchFreq χ w *
          Real.log ‖(Idele.single (.inf w) z (.inf w) : (Place.inf w).Completion)‖ = _
        rw [Idele.single_same]
      · intro u _ hu
        have hne : Place.inf u.1 ≠ Place.inf w := fun heq =>
          hu (Subtype.ext (Place.inf.inj heq))
        rw [Idele.single_ne hne, Units.val_one, norm_one, Real.log_one, mul_zero]
      · intro h; exact (h (mem_univ w_fib)).elim
    rw [hsum_v₀]
    have hmc_pos : 0 < (Place.inf w).moduleCharacter z := (Place.inf w).moduleCharacter_pos z
    have hmc_ne : ((Place.inf w).moduleCharacter z : ℂ) ≠ 0 := by exact_mod_cast hmc_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hmc_ne, ← Complex.ofReal_log hmc_pos.le,
      Place.moduleCharacter_def, Real.log_pow]
    congr 1
    push_cast
    ring

/-- Adelic toric Poisson summation formula for the weak Campana height zeta series in the
half-plane of absolute convergence `3 |Gal(E/K)| ≤ Re(s)`. -/
theorem toric_poisson_zeta (ω : Module.Basis ι K E) (m : ℕ) (S : Set (Place K))
    (hS : badBasisPlaces ω ⊆ S) (hS_fin : S.Finite)
    {s : ℂ} (hs_re : 3 * (Fintype.card Gal(E/K) : ℝ) ≤ s.re)
    (hint : Integrable
      (fun p : ToricGroup ω S hS =>
        (toricGroupCampanaIndicator ω m S hS p : ℂ) * (toricGroupHeight ω S hS p : ℂ) ^ (-s))
      (toricHaar ω S hS))
    (hsum_spec : Summable (fun χ : ToricChar ω S hS hS_fin =>
      ∫ p : ToricGroup ω S hS,
        (toricGroupCampanaIndicator ω m S hS p : ℂ) *
          (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar (-χ) p ∂(toricHaar ω S hS))) :
    Summable (fun P : TorusPoint K E =>
      if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0) ∧
    (∑' P : TorusPoint K E,
      if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0) =
      ((Nat.card (torusToToricHom ω S hS hS_fin).ker : ℂ) /
        ((toricHaar ω S hS).real (toricFundDomain ω S hS hS_fin) : ℂ)) *
        ∑' χ : ToricChar ω S hS hS_fin,
          ∫ p : ToricGroup ω S hS,
            (toricGroupCampanaIndicator ω m S hS p : ℂ) *
              (toricGroupHeight ω S hS p : ℂ) ^ (-s) * toricAddChar (-χ) p ∂(toricHaar ω S hS) := by
  let g (p : ToricGroup ω S hS) : ℂ :=
    (toricGroupCampanaIndicator ω m S hS p : ℂ) * (toricGroupHeight ω S hS p : ℂ) ^ (-s)
  let N_exp : ℕ := 3 * Fintype.card Gal(E/K)
  have hsum_inv_P : Summable (fun P : TorusPoint K E => (toricHeight P ^ N_exp)⁻¹) :=
    summable_toricHeight_inv_pow (K := K) (E := E)
  have hsum_P_real : Summable (fun P : TorusPoint K E => toricHeight P ^ (-s.re)) := by
    refine .of_nonneg_of_le (fun P => Real.rpow_nonneg (toricHeight_pos P).le _) (fun P => ?_) hsum_inv_P
    rw [← Real.rpow_natCast, ← Real.rpow_neg (toricHeight_pos P).le]
    refine Real.rpow_le_rpow_of_exponent_le (one_le_toricHeight P) ?_
    have hcast : (N_exp : ℝ) = 3 * (Fintype.card Gal(E/K) : ℝ) := by
      dsimp only [N_exp]; push_cast; rfl
    linarith
  have hcamp_le_one : ∀ p : ToricGroup ω S hS, |toricGroupCampanaIndicator ω m S hS p| ≤ 1 := by
    intro p
    obtain ⟨t, rfl⟩ := ideleToToric_surjective ω S hS hS_fin p
    rw [← globalCampanaIndicator_eq_toricGroup]
    unfold globalCampanaIndicator
    have h01 : ∀ v : Place K,
        0 ≤ localCampanaIndicator ω m S v t ∧ localCampanaIndicator ω m S v t ≤ 1 := by
      intro v
      unfold localCampanaIndicator
      split_ifs with hvS
      · norm_num
      · cases v with
        | inf _ => norm_num
        | fin v₀ =>
          dsimp only
          split_ifs <;> norm_num
    rw [abs_of_nonneg (finprod_nonneg fun v => (h01 v).1)]
    let F_c := (eventually_cofinite.mp (eventually_localCampanaIndicator_eq_one ω m S t)).toFinset
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := F_c)
      (fun v hv => Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hv))]
    have hle : ∀ (s₀ : Finset (Place K)),
        ∏ v ∈ s₀, localCampanaIndicator ω m S v t ≤ 1 := by
      intro s₀
      classical
      induction s₀ using Finset.induction_on with
      | empty => simp
      | insert a s₁ ha ih =>
        rw [Finset.prod_insert ha]
        calc
          localCampanaIndicator ω m S a t * ∏ v ∈ s₁, localCampanaIndicator ω m S v t ≤ 1 * 1 :=
            mul_le_mul (h01 a).2 ih (Finset.prod_nonneg fun v _ => (h01 v).1) zero_le_one
          _ = 1 := mul_one 1
    exact hle F_c
  have hg_norm_le : ∀ p : ToricGroup ω S hS, ‖g p‖ ≤ toricGroupHeight ω S hS p ^ (-s.re) := by
    intro p
    dsimp only [g]
    have hpos : 0 < toricGroupHeight ω S hS p :=
      zero_lt_one.trans_le (one_le_toricGroupHeight ω S hS p)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    calc
      |toricGroupCampanaIndicator ω m S hS p| * toricGroupHeight ω S hS p ^ (-s.re) ≤
          1 * toricGroupHeight ω S hS p ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (hcamp_le_one p) (Real.rpow_nonneg hpos.le _)
      _ = _ := one_mul _
  let P_fun (P : TorusPoint K E) : ℂ :=
    if IsWeakCampanaTorusPoint ω m S P then (toricHeight P : ℂ) ^ (-s) else 0
  have hP_eq_g (P : TorusPoint K E) :
      P_fun P = g (Multiplicative.toAdd (torusToToricHom ω S hS hS_fin P)) := by
    obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective P
    dsimp only [P_fun, g]
    have h1 := globalCampanaIndicator_diag_eq ω m S α
    rw [globalCampanaIndicator_eq_toricGroup ω m S hS hS_fin] at h1
    have h2 : toricHeight (QuotientGroup.mk α : TorusPoint K E) =
        toricGroupHeight ω S hS (ideleToToric ω S hS hS_fin (Idele.diag α)) :=
      toricHeight_eq_toricGroupHeight ω S hS hS_fin (QuotientGroup.mk α)
    change (if IsWeakCampanaTorusPoint ω m S (QuotientGroup.mk α) then
        (toricHeight (QuotientGroup.mk α) : ℂ) ^ (-s) else 0) =
      (toricGroupCampanaIndicator ω m S hS (ideleToToric ω S hS hS_fin (Idele.diag α)) : ℂ) *
        (toricGroupHeight ω S hS (ideleToToric ω S hS hS_fin (Idele.diag α)) : ℂ) ^ (-s)
    rw [h1, h2]
    split_ifs <;> simp
  have hsum_P : Summable P_fun := by
    refine Summable.of_norm_bounded hsum_P_real fun P => ?_
    rw [hP_eq_g, toricHeight_eq_toricGroupHeight ω S hS hS_fin P]
    exact hg_norm_le _
  choose secP hsecP using fun γ : toricLattice ω S hS hS_fin =>
    (mem_toricLattice_iff ω S hS hS_fin γ.1).mp γ.2
  have hsecP_inj : Function.Injective secP := by
    intro γ₁ γ₂ h
    apply Subtype.ext
    rw [← hsecP γ₁, ← hsecP γ₂, h]
  have hsum_lat_real : Summable (fun γ : toricLattice ω S hS hS_fin =>
      toricGroupHeight ω S hS γ.1 ^ (-s.re)) := by
    have hcomp := hsum_P_real.comp_injective hsecP_inj
    refine hcomp.congr fun γ => ?_
    dsimp only [Function.comp_apply]
    rw [toricHeight_eq_toricGroupHeight ω S hS hS_fin (secP γ), hsecP γ]
  have hg_cont : Continuous g := by
    refine (Complex.continuous_ofReal.comp
      (continuous_toricGroupCampanaIndicator ω m S hS)).mul ?_
    refine (Complex.continuous_ofReal.comp (continuous_toricGroupHeight ω S hS)).cpow
      continuous_const fun p => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_mem_slitPlane]
    exact zero_lt_one.trans_le (one_le_toricGroupHeight ω S hS p)
  let f (x : ToricGroup ω S hS) : ℂ :=
    ∑' γ : toricLattice ω S hS hS_fin, g (γ +ᵥ x)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨U, hU_cpt, hU_nhds⟩ := exists_compact_mem_nhds x₀
    have hneg_cpt : IsCompact ((fun x => -x) '' U) := hU_cpt.image continuous_neg
    have hbdd_cpt : IsCompact ((toricGroupHeight ω S hS) '' ((fun x => -x) '' U)) :=
      hneg_cpt.image (continuous_toricGroupHeight ω S hS)
    obtain ⟨M_U, hMU_ub⟩ := hbdd_cpt.bddAbove
    have h1_le_MU : 1 ≤ M_U :=
      (one_le_toricGroupHeight ω S hS (-x₀)).trans
        (hMU_ub ⟨-x₀, ⟨x₀, mem_of_mem_nhds hU_nhds, rfl⟩, rfl⟩)
    have hMU_pos : 0 < M_U := zero_lt_one.trans_le h1_le_MU
    have hs_pos : 0 < s.re := by
      have hcard_pos : (0 : ℝ) < (Fintype.card Gal(E/K) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      linarith
    have hcontOn : ContinuousOn f U := by
      refine continuousOn_tsum
        (u := fun γ : toricLattice ω S hS hS_fin =>
          (M_U ^ s.re) * toricGroupHeight ω S hS γ.1 ^ (-s.re))
        (fun γ => (hg_cont.comp ((continuous_const).add continuous_id)).continuousOn)
        (hsum_lat_real.mul_left (M_U ^ s.re))
        (fun γ x hxU => ?_)
      change ‖g (γ.1 + x)‖ ≤ (M_U ^ s.re) * toricGroupHeight ω S hS γ.1 ^ (-s.re)
      refine (hg_norm_le (γ.1 + x)).trans ?_
      have hsubm : toricGroupHeight ω S hS γ.1 ≤
          toricGroupHeight ω S hS (γ.1 + x) * toricGroupHeight ω S hS (-x) := by
        have h1 := toricGroupHeight_add_le ω S hS hS_fin (γ.1 + x) (-x)
        simpa [add_neg_cancel_right] using h1
      have hneg_le : toricGroupHeight ω S hS (-x) ≤ M_U :=
        hMU_ub ⟨-x, ⟨x, hxU, rfl⟩, rfl⟩
      have hγ_le : toricGroupHeight ω S hS γ.1 ≤ toricGroupHeight ω S hS (γ.1 + x) * M_U :=
        hsubm.trans (mul_le_mul_of_nonneg_left hneg_le
          (zero_le_one.trans (one_le_toricGroupHeight ω S hS (γ.1 + x))))
      have hdiv_le : toricGroupHeight ω S hS γ.1 / M_U ≤ toricGroupHeight ω S hS (γ.1 + x) :=
        (div_le_iff₀ hMU_pos).mpr hγ_le
      have hdiv_pos : 0 < toricGroupHeight ω S hS γ.1 / M_U :=
        div_pos (zero_lt_one.trans_le (one_le_toricGroupHeight ω S hS γ.1)) hMU_pos
      have hg1_pos : 0 < toricGroupHeight ω S hS γ.1 :=
        zero_lt_one.trans_le (one_le_toricGroupHeight ω S hS γ.1)
      have hg2_pos : 0 < toricGroupHeight ω S hS (γ.1 + x) :=
        zero_lt_one.trans_le (one_le_toricGroupHeight ω S hS (γ.1 + x))
      have hrpow_pos : (toricGroupHeight ω S hS γ.1 / M_U) ^ s.re ≤
          toricGroupHeight ω S hS (γ.1 + x) ^ s.re :=
        Real.rpow_le_rpow hdiv_pos.le hdiv_le hs_pos.le
      have hrpow : toricGroupHeight ω S hS (γ.1 + x) ^ (-s.re) ≤
          (toricGroupHeight ω S hS γ.1 / M_U) ^ (-s.re) := by
        rw [Real.rpow_neg hg2_pos.le, Real.rpow_neg hdiv_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hdiv_pos _) hrpow_pos
      calc
        toricGroupHeight ω S hS (γ.1 + x) ^ (-s.re) ≤
            (toricGroupHeight ω S hS γ.1 / M_U) ^ (-s.re) := hrpow
        _ = M_U ^ s.re * toricGroupHeight ω S hS γ.1 ^ (-s.re) := by
          rw [Real.div_rpow hg1_pos.le hMU_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hMU_pos.le, neg_neg, mul_comm]
    exact hcontOn.continuousAt hU_nhds
  have hf_per : ∀ (γ : toricLattice ω S hS hS_fin) (x : ToricGroup ω S hS),
      f (γ +ᵥ x) = f x := by
    intro γ x
    dsimp only [f]
    let eqv : toricLattice ω S hS hS_fin ≃ toricLattice ω S hS hS_fin :=
      Equiv.addRight (-γ)
    rw [← eqv.tsum_eq]
    refine tsum_congr fun γ' => ?_
    change g ((γ' + -γ).1 + (γ.1 + x)) = g (γ'.1 + x)
    have hadd : (γ' + -γ).1 + (γ.1 + x) = γ'.1 + x := by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    rw [hadd]
  have : Countable (toricLattice ω S hS hS_fin) := countable_of_Lindelof_of_discrete
  let s_fd := toricFundDomain ω S hS hS_fin
  have hs_fd := isAddFundamentalDomain_toricFundDomain ω S hS hS_fin
  have hvol_ne_top := toricFundDomain_measure_ne_top ω S hS hS_fin
  have hcoeff : ∀ χ : ToricChar ω S hS hS_fin,
      (∫ x in s_fd, f x * toricAddChar (-χ) x ∂(toricHaar ω S hS)) =
        ∫ p : ToricGroup ω S hS, g p * toricAddChar (-χ) p ∂(toricHaar ω S hS) := by
    intro χ
    have hint_χ : Integrable (fun p => g p * toricAddChar (-χ) p) (toricHaar ω S hS) := by
      refine ⟨hint.1.mul (continuous_toricAddChar (-χ)).aestronglyMeasurable, ?_⟩
      have hnorm_eq : (fun p => ‖g p * toricAddChar (-χ) p‖ₑ) = fun p => ‖g p‖ₑ := by
        funext p
        rw [← enorm_norm, norm_mul, norm_toricAddChar, mul_one, enorm_norm]
      rw [HasFiniteIntegral, hnorm_eq]
      exact hint.2
    have hunf := Thesis.unfold_periodize_add hs_fd (Equiv.refl (toricLattice ω S hS hS_fin)) hint_χ
    rw [← hunf.2.1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [f, Equiv.refl_apply]
    rw [← tsum_mul_right]
    refine tsum_congr fun γ => ?_
    change g (γ.1 + x) * toricAddChar (-χ) x =
      g (γ.1 + x) * toricAddChar (-χ) (γ.1 + x)
    rw [AddChar.map_add_eq_mul, toricAddChar_lattice (-χ) γ, one_mul]
  have hqs := Thesis.quotient_series hs_fd hvol_ne_top
    toricAddChar continuous_toricAddChar toricAddChar_zero toricAddChar_add
    norm_toricAddChar toricAddChar_lattice (toricChar_separates ω S hS hS_fin)
    (fun χ hχ => toricAddChar_ne_one_of_ne_zero hχ)
    f hf_cont hf_per _ hsum_spec hcoeff
  have hf0 : f 0 = ∑' γ : toricLattice ω S hS hS_fin, g γ.1 := by
    dsimp only [f]
    refine tsum_congr fun γ => ?_
    change g (γ.1 + 0) = g γ.1
    rw [add_zero]
  let kerT := (torusToToricHom ω S hS hS_fin).ker
  have hker_fin : (kerT : Set (TorusPoint K E)).Finite :=
    finite_ker_torusToToricHom ω S hS hS_fin
  have : Finite kerT := hker_fin.to_subtype
  cases nonempty_fintype kerT
  let fibEquiv : kerT × toricLattice ω S hS hS_fin ≃ TorusPoint K E :=
    { toFun := fun ⟨k, γ⟩ => k.1 * secP γ
      invFun := fun P =>
        let γ : toricLattice ω S hS hS_fin :=
          ⟨Multiplicative.toAdd (torusToToricHom ω S hS hS_fin P), ⟨P, rfl⟩⟩
        ⟨⟨P * (secP γ)⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          have h1 : torusToToricHom ω S hS hS_fin (secP γ) =
              Multiplicative.ofAdd γ.1 :=
            Multiplicative.toAdd.injective (hsecP γ)
          rw [h1]
          change torusToToricHom ω S hS hS_fin P *
            (torusToToricHom ω S hS hS_fin P)⁻¹ = 1
          exact mul_inv_cancel _⟩, γ⟩
      left_inv := fun ⟨k, γ⟩ => by
        have hγ_eq : (⟨Multiplicative.toAdd (torusToToricHom ω S hS hS_fin (k.1 * secP γ)),
            ⟨k.1 * secP γ, rfl⟩⟩ : toricLattice ω S hS hS_fin) = γ := by
          apply Subtype.ext
          change Multiplicative.toAdd (torusToToricHom ω S hS hS_fin (k.1 * secP γ)) = γ.1
          rw [map_mul, show torusToToricHom ω S hS hS_fin k.1 = 1 from k.2, one_mul, hsecP γ]
        refine Prod.ext ?_ hγ_eq
        apply Subtype.ext
        change (k.1 * secP γ) * (secP _)⁻¹ = k.1
        rw [hγ_eq, mul_inv_cancel_right]
      right_inv := fun P => by
        dsimp only
        exact inv_mul_cancel_right _ _ }
  have hsum_fib : (∑' P : TorusPoint K E, P_fun P) =
      (Nat.card kerT : ℂ) * ∑' γ : toricLattice ω S hS hS_fin, g γ.1 := by
    rw [← fibEquiv.tsum_eq]
    have hcomp_eq : (fun x : kerT × toricLattice ω S hS hS_fin => P_fun (fibEquiv x)) =
        fun x => g x.2.1 := by
      funext ⟨k, γ⟩
      dsimp only [fibEquiv, Equiv.coe_fn_mk]
      rw [hP_eq_g, map_mul, show torusToToricHom ω S hS hS_fin k.1 = 1 from k.2,
        one_mul, hsecP γ]
    rw [hcomp_eq]
    have hsum_prod : Summable (fun x : kerT × toricLattice ω S hS hS_fin => g x.2.1) :=
      (hsum_P.comp_injective fibEquiv.injective).congr fun x => congrFun hcomp_eq x
    rw [hsum_prod.tsum_prod, tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  refine ⟨hsum_P, ?_⟩
  have hvol_ne : (((toricHaar ω S hS).real s_fd : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (toricFundDomain_vol_pos ω S hS hS_fin).ne'
  rw [hsum_fib, ← hf0]
  calc
    (Nat.card kerT : ℂ) * f 0 =
        ((Nat.card kerT : ℂ) / ((toricHaar ω S hS).real s_fd : ℂ)) *
          (((toricHaar ω S hS).real s_fd : ℂ) * f 0) := by
      field_simp [hvol_ne]
    _ = _ := by rw [← hqs]

end CharactersAndPoisson

end TruthMines.Results.NormFormCampanaManin
