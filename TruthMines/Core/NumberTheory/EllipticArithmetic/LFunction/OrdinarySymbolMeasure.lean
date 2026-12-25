module

public import Mathlib.NumberTheory.Padics.Measure.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.UnramifiedHeckePowers
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.RamifiedHecke
import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# The ordinary measure of a weight-two modular symbol

An integral ordinary eigensymbol yields a unique Mathlib abstract measure
on the p-adic integers with the classical p-stabilized cylinder values.
The proof constructs the unit root by Hensel's lemma, derives the residue
refinement identity from the existing prime Hecke action and integral
translation on symbols, and obtains a continuous linear functional by
taking the limit of compatible Riemann sums.

See Robert Pollack, *Overconvergent Modular Symbols*, §2.12 and §5.1,
https://math.bu.edu/people/rpollack/Papers/Overconvergent_modular_symbols.pdf.
The result is stated for ordinary integral eigensymbols at primes away
from the level. It does not assert interpolation of complex L-values or
construct an eigensymbol from a modular form.
-/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators AbstractMeasure Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.OrdinarySymbolMeasure

/-- The finer residue classes numbered by parent and extra p-adic digit. -/
def residueChildren (p n : ℕ) : Fin (p ^ n) × Fin p ≃ Fin (p ^ (n + 1)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (pow_succ' p n).symm))

/-- The canonical representative of a parent residue with its extra digit. -/
theorem residueChildren_val (p n : ℕ) (a : Fin (p ^ n)) (j : Fin p) :
    (residueChildren p n (a,j)).val = a.val + p ^ n * j.val := rfl

variable {p : ℕ} [Fact p.Prime]

private def residueSum (M : ∀ n : ℕ, Fin (p ^ n) → ℤ_[p]) (n : ℕ)
    (f : C(ℤ_[p], ℤ_[p])) : ℤ_[p] :=
  ∑ a : Fin (p ^ n), M n a * f (a.val : ℤ_[p])

private theorem residueSum_step (M : ∀ n : ℕ, Fin (p ^ n) → ℤ_[p])
    (hM : ∀ n a, M n a = ∑ j : Fin p, M (n + 1) (residueChildren p n (a,j)))
    (n : ℕ) (f : C(ℤ_[p], ℤ_[p])) :
    residueSum M (n + 1) f - residueSum M n f =
      ∑ a : Fin (p ^ n), ∑ j : Fin p,
        M (n + 1) (residueChildren p n (a,j)) *
          (f ((residueChildren p n (a,j)).val : ℤ_[p]) - f (a.val : ℤ_[p])) := by
  have hone : residueSum M (n + 1) f =
      ∑ a : Fin (p ^ n), ∑ j : Fin p,
        M (n + 1) (residueChildren p n (a,j)) * f ((residueChildren p n (a,j)).val : ℤ_[p]) := by
    unfold residueSum
    rw [← Equiv.sum_comp (residueChildren p n) (fun b => M (n + 1) b * f (b.val : ℤ_[p])),
      Fintype.sum_prod_type]
  have hzero : residueSum M n f =
      ∑ a : Fin (p ^ n), ∑ j : Fin p,
        M (n + 1) (residueChildren p n (a,j)) * f (a.val : ℤ_[p]) := by
    unfold residueSum
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hM n a, Finset.sum_mul]
  rw [hone, hzero, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  simp only [mul_sub]

private theorem residueSum_norm (M : ∀ n : ℕ, Fin (p ^ n) → ℤ_[p])
    (n : ℕ) (f : C(ℤ_[p], ℤ_[p])) : ‖residueSum M n f‖ ≤ ‖f‖ := by
  unfold residueSum
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) ?_
  intro a _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
    (f.norm_coe_le_norm _)

private theorem child_dist_le (n : ℕ) (a : Fin (p ^ n)) (j : Fin p) :
    dist ((residueChildren p n (a,j)).val : ℤ_[p]) (a.val : ℤ_[p]) ≤ ‖(p : ℤ_[p])‖ ^ n := by
  rw [dist_eq_norm, residueChildren_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    add_sub_cancel_left, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)

private theorem norm_p_pow_tendsto :
    Tendsto (fun n : ℕ => ‖(p : ℤ_[p])‖ ^ n) atTop (𝓝 0) := by
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp

private theorem residueSum_cauchy (M : ∀ n : ℕ, Fin (p ^ n) → ℤ_[p])
    (hM : ∀ n a, M n a = ∑ j : Fin p, M (n + 1) (residueChildren p n (a,j)))
    (f : C(ℤ_[p], ℤ_[p])) : CauchySeq (fun n => residueSum M n f) := by
  refine Metric.cauchySeq_iff'.mpr (fun ε hε => ?_)
  obtain ⟨δ, hδ, huf⟩ :=
    (Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous)) (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((norm_p_pow_tendsto (p := p)).eventually (gt_mem_nhds hδ))
  have hstep (n : ℕ) (hn : N ≤ n) :
      dist (residueSum M (n + 1) f) (residueSum M n f) < ε := by
    rw [dist_eq_norm, residueSum_step M hM]
    apply lt_of_le_of_lt _ (show ε/2 < ε from by linarith)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    intro a _
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    intro j _
    have hlt := huf ((child_dist_le n a j).trans_lt (hN n hn))
    rw [dist_eq_norm] at hlt
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hlt.le
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simpa using hε
  | succ n hn hind =>
    exact (IsUltrametricDist.dist_triangle_max _ (residueSum M n f) _).trans_lt
      (max_lt (hstep n hn) hind)

private theorem exists_measure_of_residue_masses (M : ∀ n : ℕ, Fin (p ^ n) → ℤ_[p])
    (hM : ∀ n a, M n a = ∑ j : Fin p, M (n + 1) (residueChildren p n (a,j))) :
    ∃ μ : D(ℤ_[p], ℤ_[p]), ∀ f : C(ℤ_[p], ℤ_[p]),
      Tendsto (fun n => residueSum M n f) atTop (𝓝 (μ f)) := by
  choose L hL using fun f : C(ℤ_[p], ℤ_[p]) =>
    cauchySeq_tendsto_of_complete (residueSum_cauchy M hM f)
  let l : C(ℤ_[p], ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := L
      map_add' := fun f g => by
        apply tendsto_nhds_unique (hL (f+g))
        simpa only [residueSum, ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib] using
          (hL f).add (hL g)
      map_smul' := fun c f => by
        apply tendsto_nhds_unique (hL (c • f))
        simpa only [residueSum, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_left_comm] using (tendsto_const_nhds.mul (hL f)) }
  have hb : ∀ f, ‖l f‖ ≤ 1 * ‖f‖ := by
    intro f
    rw [one_mul]
    exact le_of_tendsto (hL f).norm (Eventually.of_forall (fun n => residueSum_norm M n f))
  refine ⟨AbstractMeasure.toCLMEquiv.symm (l.mkContinuous 1 hb), fun f => ?_⟩
  rw [AbstractMeasure.coe_symm_toCLMEquiv, LinearMap.mkContinuous_apply]
  exact hL f

/-- The p-adic residue cylinder at the canonical representative. -/
def cylinderSet (n : ℕ) (a : Fin (p ^ n)) : Set ℤ_[p] :=
  Metric.closedBall (a.val : ℤ_[p]) ((p : ℝ) ^ (-n : ℤ))

/-- A residue cylinder is exactly the fiber of the reduction map. -/
theorem mem_cylinderSet (n : ℕ) (a : Fin (p ^ n)) (x : ℤ_[p]) :
    x ∈ cylinderSet n a ↔ PadicInt.toZModPow n x = (a.val : ZMod (p ^ n)) := by
  rw [cylinderSet, Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero]

/-- The continuous indicator of a p-adic residue cylinder. -/
def cylinderIndicator (n : ℕ) (a : Fin (p ^ n)) : C(ℤ_[p], ℤ_[p]) :=
  ⟨(cylinderSet n a).indicator (fun _ => 1), by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact (IsUltrametricDist.isClopen_closedBall _ (zpow_ne_zero _ hp)).continuous_indicator
      continuous_const⟩

/-- Evaluate a cylinder indicator by reduction modulo the indicated power of p. -/
theorem cylinderIndicator_apply (n : ℕ) (a : Fin (p ^ n)) (x : ℤ_[p]) :
    cylinderIndicator n a x = if PadicInt.toZModPow n x = (a.val : ZMod (p ^ n)) then 1 else 0 := by
  change (cylinderSet n a).indicator (fun _ => 1) x = _
  by_cases h : PadicInt.toZModPow n x = (a.val : ZMod (p ^ n))
  · rw [ite_eq_left h, Set.indicator_of_mem ((mem_cylinderSet n a x).mpr h)]
  · rw [ite_eq_right h, Set.indicator_of_notMem (fun hx => h ((mem_cylinderSet n a x).mp hx))]

/-- A cylinder indicator is the Kronecker delta on canonical representatives. -/
theorem cylinderIndicator_at_repr (n : ℕ) (a b : Fin (p ^ n)) :
    cylinderIndicator n a (b.val : ℤ_[p]) = if b = a then 1 else 0 := by
  rw [cylinderIndicator_apply, map_natCast]
  have hiff : (b.val : ZMod (p ^ n)) = (a.val : ZMod (p ^ n)) ↔ b = a := by
    constructor
    · intro h
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using congrArg ZMod.val h
    · rintro rfl
      rfl
  simp only [hiff]

private theorem cylinderIndicator_child (n k : ℕ) (hk : n ≤ k) (a : Fin (p ^ n))
    (b : Fin (p ^ k)) (j : Fin p) :
    cylinderIndicator n a ((residueChildren p k (b,j)).val : ℤ_[p]) =
      cylinderIndicator n a (b.val : ℤ_[p]) := by
  rw [cylinderIndicator_apply, cylinderIndicator_apply, map_natCast, map_natCast, residueChildren_val,
    Nat.cast_add, Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff (p^k) (p^n)).mpr (pow_dvd_pow p hk), zero_mul, add_zero]

private theorem residueSum_cylinderIndicator (M : ∀ n : ℕ, Fin (p ^ n) → ℤ_[p])
    (hM : ∀ n a, M n a = ∑ j : Fin p, M (n + 1) (residueChildren p n (a,j)))
    (n : ℕ) (a : Fin (p ^ n)) (k : ℕ) (hk : n ≤ k) :
    residueSum M k (cylinderIndicator n a) = M n a := by
  induction k, hk using Nat.le_induction with
  | base => simp [residueSum, cylinderIndicator_at_repr, mul_ite]
  | succ k hk ih =>
    have hs : residueSum M (k + 1) (cylinderIndicator n a) -
        residueSum M k (cylinderIndicator n a) = 0 := by
      rw [residueSum_step M hM]
      simp only [cylinderIndicator_child n k hk, sub_self, mul_zero, Finset.sum_const_zero]
    exact (sub_eq_zero.mp hs).trans ih

private theorem exists_measure_of_residue_masses_spec (M : ∀ n : ℕ, Fin (p ^ n) → ℤ_[p])
    (hM : ∀ n a, M n a = ∑ j : Fin p, M (n + 1) (residueChildren p n (a,j))) :
    ∃ μ : D(ℤ_[p], ℤ_[p]), ∀ n a, μ (cylinderIndicator n a) = M n a := by
  obtain ⟨μ, hμ⟩ := exists_measure_of_residue_masses M hM
  refine ⟨μ, fun n a => tendsto_nhds_unique (hμ (cylinderIndicator n a)) ?_⟩
  apply tendsto_const_nhds.congr'
  exact eventually_atTop.mpr ⟨n, fun k hk => (residueSum_cylinderIndicator M hM n a k hk).symm⟩

private def residueIndex (n : ℕ) (x : ℤ_[p]) : Fin (p ^ n) :=
  letI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  ⟨(PadicInt.toZModPow n x).val, ZMod.val_lt _⟩

private theorem residueIndex_cast (n : ℕ) (x : ℤ_[p]) :
    ((residueIndex n x).val : ZMod (p ^ n)) = PadicInt.toZModPow n x := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.natCast_zmod_val _

/-- A residue cylinder is the disjoint sum of its p finer cylinders. -/
theorem cylinderIndicator_sum_residueChildren (n : ℕ) (a : Fin (p^n)) :
    cylinderIndicator n a = ∑ j : Fin p, cylinderIndicator (n+1) (residueChildren p n (a,j)) := by
  classical
  ext x
  obtain ⟨⟨b,j⟩, hb⟩ := (residueChildren p n).surjective (residueIndex (n+1) x)
  have hx : PadicInt.toZModPow (n+1) x = ((residueChildren p n (b,j)).val : ZMod (p^(n+1))) := by
    rw [hb, residueIndex_cast]
  have hxp : PadicInt.toZModPow n x = (b.val : ZMod (p^n)) := by
    have hcomp := DFunLike.congr_fun
      (PadicInt.zmod_cast_comp_toZModPow n (n+1) (Nat.le_succ n)) x
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n)) (PadicInt.toZModPow (n+1) x) = _ at hcomp
    rw [← hcomp, hx, map_natCast, residueChildren_val, Nat.cast_add, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (p^n)), zero_mul, add_zero]
  rw [cylinderIndicator_apply, hxp, ← map_natCast (PadicInt.toZModPow n) b.val,
    ← cylinderIndicator_apply, cylinderIndicator_at_repr]
  simp only [ContinuousMap.sum_apply]
  have hstep (i : Fin p) : cylinderIndicator (n+1) (residueChildren p n (a,i)) x =
      if (b,j) = (a,i) then 1 else 0 := by
    rw [cylinderIndicator_apply, hx, ← map_natCast (PadicInt.toZModPow (n+1)) (residueChildren p n (b,j)).val,
      ← cylinderIndicator_apply, cylinderIndicator_at_repr]
    simp only [Equiv.apply_eq_iff_eq]
  simp_rw [hstep]
  by_cases h : b = a
  · subst b
    simp [Prod.mk.injEq, eq_comm (a := j)]
  · simp [Prod.mk.injEq,h]

private def residueStep (n : ℕ) (f : C(ℤ_[p], ℤ_[p])) : C(ℤ_[p], ℤ_[p]) :=
  ∑ a : Fin (p ^ n), f (a.val : ℤ_[p]) • cylinderIndicator n a

private theorem residueStep_apply (n : ℕ) (f : C(ℤ_[p], ℤ_[p])) (x : ℤ_[p]) :
    residueStep n f x = f ((residueIndex n x).val : ℤ_[p]) := by
  have hit (b : Fin (p^n)) :
      PadicInt.toZModPow n x = (b.val : ZMod (p^n)) ↔ b = residueIndex n x := by
    rw [← residueIndex_cast n x]
    constructor
    · intro h
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt b.isLt, ZMod.val_natCast_of_lt (residueIndex n x).isLt]
        using (congrArg ZMod.val h).symm
    · rintro rfl
      rfl
  simp [residueStep, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    cylinderIndicator_apply, hit, mul_ite]

private theorem residueStep_tendsto (f : C(ℤ_[p], ℤ_[p])) :
    Tendsto (fun n => residueStep n f) atTop (𝓝 f) := by
  refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
  obtain ⟨δ, hδ, hu⟩ :=
    (Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous)) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((norm_p_pow_tendsto (p := p)).eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_lt_iff _ hε).mpr (fun x => ?_)
  rw [ContinuousMap.sub_apply, residueStep_apply, ← dist_eq_norm, dist_comm]
  apply hu
  have hc : x ∈ cylinderSet n (residueIndex n x) :=
    (mem_cylinderSet n (residueIndex n x) x).mpr (residueIndex_cast n x).symm
  have hd : dist x ((residueIndex n x).val : ℤ_[p]) ≤ ‖(p : ℤ_[p])‖ ^ n := by
    simpa only [cylinderSet, Metric.mem_closedBall, PadicInt.norm_p, zpow_neg, zpow_natCast, inv_pow]
      using hc
  exact hd.trans_lt (hN n hn)

/-- A p-adic measure is determined by its values on residue cylinders. -/
theorem measure_ext_cylinders {μ ν : D(ℤ_[p], ℤ_[p])}
    (h : ∀ n a, μ (cylinderIndicator n a) = ν (cylinderIndicator n a)) : μ = ν := by
  apply AbstractMeasure.ext
  intro f
  have he (n) : μ (residueStep n f) = ν (residueStep n f) := by
    simp only [residueStep, map_sum, map_smul, h]
  have hμ := ((AbstractMeasure.toCLMEquiv μ).continuous.tendsto f).comp (residueStep_tendsto f)
  have hν := ((AbstractMeasure.toCLMEquiv ν).continuous.tendsto f).comp (residueStep_tendsto f)
  simp only [Function.comp_def, AbstractMeasure.coe_toCLMEquiv] at hμ hν
  exact tendsto_nhds_unique hμ (hν.congr' (Eventually.of_forall (fun n => (he n).symm)))

private theorem existsUnique_measure_of_residue_masses (M : ∀ n : ℕ, Fin (p ^ n) → ℤ_[p])
    (hM : ∀ n a, M n a = ∑ j : Fin p, M (n + 1) (residueChildren p n (a,j))) :
    ∃! μ : D(ℤ_[p], ℤ_[p]), ∀ n a, μ (cylinderIndicator n a) = M n a := by
  obtain ⟨μ, hμ⟩ := exists_measure_of_residue_masses_spec M hM
  exact ⟨μ, hμ, fun ν hν => measure_ext_cylinders (fun n a => (hν n a).trans (hμ n a).symm)⟩

/-- The ordinary Hecke polynomial has exactly one p-adic unit root. -/
theorem existsUnique_ordinaryUnitRoot (a : ℤ_[p]ˣ) :
    ∃! α : ℤ_[p]ˣ, (α : ℤ_[p])^2 - (a : ℤ_[p]) * (α : ℤ_[p]) + (p : ℤ_[p]) = 0 := by
  let P : Polynomial ℤ_[p] := Polynomial.X^2 -
    Polynomial.C (a : ℤ_[p]) * Polynomial.X + Polynomial.C (p : ℤ_[p])
  have hPa : P.aeval (a : ℤ_[p]) = (p : ℤ_[p]) := by
    simp [P, pow_two]
  have hDa : P.derivative.aeval (a : ℤ_[p]) = (a : ℤ_[p]) := by
    simp [P, add_mul]
  have ha : ‖(a : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp a.isUnit
  have hp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hH : ‖P.aeval (a : ℤ_[p])‖ < ‖P.derivative.aeval (a : ℤ_[p])‖ ^ 2 := by
    simpa only [hPa, hDa, ha, one_pow] using hp
  obtain ⟨x, hx, hxa, _, _⟩ := hensels_lemma hH
  have hlt : ‖x - (a : ℤ_[p])‖ < ‖(a : ℤ_[p])‖ := by
    rwa [hDa] at hxa
  have hxN : ‖x‖ = 1 := by
    have ht := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rwa [sub_add_cancel, max_eq_right hlt.le, ha] at ht
  let α : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr hxN).unit
  have hαx : (α : ℤ_[p]) = x := IsUnit.unit_spec _
  have hα : (α : ℤ_[p])^2 - (a : ℤ_[p]) * (α : ℤ_[p]) + (p : ℤ_[p]) = 0 := by
    rw [hαx]
    simpa [P] using hx
  refine ⟨α, hα, fun β hβ => ?_⟩
  apply Units.ext
  have hfactor : ((β : ℤ_[p]) - (α : ℤ_[p])) *
      ((β : ℤ_[p]) - ((a : ℤ_[p]) - (α : ℤ_[p]))) = 0 := by
    linear_combination hβ - hα
  rcases mul_eq_zero.mp hfactor with h | h
  · exact sub_eq_zero.mp h
  · have heq : (β : ℤ_[p]) = (a : ℤ_[p]) - x := by rwa [hαx, sub_eq_zero] at h
    have hβN : ‖(β : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp β.isUnit
    have hn : ‖(a : ℤ_[p]) - x‖ < 1 := by simpa only [norm_sub_rev, ha] using hlt
    exact (hn.ne (heq ▸ hβN)).elim

open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.HeckeMatrix
open ModularGroup
open scoped Pointwise

private theorem maninCuspAt_one_val : (maninCuspAt 1).val = (OnePoint.infty : OnePoint ℝ) := by
  rw [← map_one projectiveModularQuotient, maninCuspAt_integral_val]
  simp

private theorem primeHeckeCusp_infty (i : Option (ZMod p)) :
    primeHeckeCusp p i (maninCuspAt 1) = maninCuspAt 1 := by
  apply Subtype.ext
  rw [primeHeckeCusp_val, maninCuspAt_one_val]
  rfl

private theorem primeHeckeCusp_rational (i : Option (ZMod p)) (q : ℚ) :
    primeHeckeCusp p i (rationalManinCusp q) =
      rationalManinCusp (match i with | none => (p : ℚ) * q | some b => (q + b.val) / p) := by
  apply Subtype.ext
  rw [primeHeckeCusp_val]
  cases i <;> simp only [rationalManinCusp_val, OnePoint.map_some, Rat.cast_mul, Rat.cast_add,
    Rat.cast_div, Rat.cast_natCast]

/-- Evaluate a weight-two integral symbol from infinity to a rational cusp. -/
def symbolAt {R : Type*} [AddCommGroup R] (N : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (q : ℚ) : R :=
  φ (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp q))

/-- The good-prime operator contributes the diagonal rational evaluation
as well as the full sum of upper lifts. -/
theorem symbolAt_comp_weightTwoHecke {R : Type*} [AddCommGroup R] {N : ℕ} (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (q : ℚ) :
    symbolAt N (φ.comp (weightTwoHecke N p (Fact.out : p.Prime).pos hcop)) q =
      symbolAt N φ ((p : ℚ) * q) + ∑ b : ZMod p, symbolAt N φ ((q + b.val) / p) := by
  change φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop
    (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp q))) = _
  rw [weightTwoHecke_prime, weightTwoHeckePrime_edge, map_sum, Fintype.sum_option]
  simp only [symbolAt, primeHeckeCusp_infty, primeHeckeCusp_rational]

/-- The unramified prime eigenrelation on rational cusp values, with no
ordinarity or topological hypothesis on the coefficient ring. -/
theorem symbolAt_Hecke_eigenrelation {R : Type*} [Ring R] {N : ℕ} (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (a : R)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = a * φ s)
    (q : ℚ) :
    a * symbolAt N φ q = symbolAt N φ ((p : ℚ) * q) +
      ∑ b : ZMod p, symbolAt N φ ((q + b.val) / p) := by
  rw [← symbolAt_comp_weightTwoHecke hcop φ q]
  exact (hφ (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp q))).symm

/-- At a prime dividing the modular-symbol level, precomposing by the
integral `U_p` sums precisely the `p` rational lifts. -/
theorem symbolAt_comp_weightTwoUp {R : Type*} [AddCommGroup R] (N : ℕ) (hpN : p ∣ N)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R) (q : ℚ) :
    symbolAt N (φ.comp (weightTwoUp N p hpN)) q =
      ∑ b : ZMod p, symbolAt N φ ((q + b.val) / p) := by
  change φ (weightTwoUp N p hpN (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp q))) = _
  rw [weightTwoUp_edge, map_sum]
  simp only [symbolAt, primeHeckeCusp_infty, primeHeckeCusp_rational]

/-- The unramified Hecke relation written as the sum over the actual p digits. -/
theorem symbolAt_Hecke_digit_sum {A : Type*} [Ring A] {N : ℕ} (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] A) (a : A)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = a * φ s)
    (q : ℚ) :
    (∑ j : Fin p, symbolAt N φ ((q+j.val)/p)) =
      a * symbolAt N φ q - symbolAt N φ ((p : ℚ)*q) := by
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  have hev (j : Fin p) : (e j).val = j.val := by
    cases p with
    | zero => exact Fin.elim0 j
    | succ p => rfl
  calc
    _ = ∑ j : Fin p, symbolAt N φ ((q + (e j).val)/p) := by simp only [hev]
    _ = ∑ b : ZMod p, symbolAt N φ ((q + b.val)/p) := Equiv.sum_comp e (fun b : ZMod p ↦ symbolAt N φ ((q + b.val)/p))
    _ = _ := by
      have h := symbolAt_Hecke_eigenrelation hcop φ a hφ q
      exact (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans h.symm)

private theorem translation_det_ne_zero (k : ℤ) : (translationMatrix k).det ≠ 0 := by
  simp [translationMatrix, Matrix.det_fin_two]

private theorem translationCusp_val (k : ℤ) (x : ManinCusps) :
    (rationalCuspTranslate (ratGL (translationMatrix k) (translation_det_ne_zero k)) x).val =
      OnePoint.map (fun z : ℝ => z + k) x.val := by
  simpa only [translationMatrix, Int.cast_one, one_mul, div_one] using
    (upperCusp_val 1 k 1 one_ne_zero (translation_det_ne_zero k) x)

private theorem translationCusp_rational (k : ℤ) (q : ℚ) :
    rationalCuspTranslate (ratGL (translationMatrix k) (translation_det_ne_zero k)) (rationalManinCusp q) =
      rationalManinCusp (q + k) := by
  apply Subtype.ext
  rw [translationCusp_val]
  simp only [rationalManinCusp_val, OnePoint.map_some, Rat.cast_add, Rat.cast_intCast]

private theorem translationCusp_infty (k : ℤ) :
    rationalCuspTranslate (ratGL (translationMatrix k) (translation_det_ne_zero k)) (maninCuspAt 1) =
      maninCuspAt 1 := by
  apply Subtype.ext
  rw [translationCusp_val, maninCuspAt_one_val]
  rfl

/-- Translating the rational endpoint by an integer does not change its symbol from infinity. -/
theorem symbolAt_add_int {R : Type*} [AddCommGroup R] (N : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] R)
    (q : ℚ) (k : ℤ) : symbolAt N φ (q + k) = symbolAt N φ q := by
  have h := cuspQ_translAct N k
    (cuspDivisorFromInfty (rationalManinCusp q) - cuspDivisorFromInfty (maninCuspAt 1))
  unfold translAct matrixAct at h
  rw [rationalDegreeZeroRep_edge, translationCusp_rational, translationCusp_infty] at h
  change φ (cuspQ N (cuspDivisorFromInfty (rationalManinCusp (q+k)) -
    cuspDivisorFromInfty (maninCuspAt 1))) =
      φ (cuspQ N (cuspDivisorFromInfty (rationalManinCusp q) -
        cuspDivisorFromInfty (maninCuspAt 1)))
  exact congrArg φ h

/-- Multiplication of the numerator's rational cusp by p descends to the preceding
residue level, since it changes the reduced representative only by an integer. -/
theorem symbolAt_scaled_eq_previous {A : Type*} [AddCommGroup A] {N : ℕ}
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] A) (n : ℕ) (a : ZMod (p^(n+1))) :
    symbolAt N φ ((p : ℚ) * ((a.val : ℚ) / (p : ℚ)^(n+1))) =
      symbolAt N φ (((ZMod.castHom (pow_dvd_pow p (Nat.le_succ n))
        (ZMod (p^n)) a).val : ℚ) / (p : ℚ)^n) := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let _ : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hval : (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n)) a).val =
      a.val % p^n := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  have ht : ((a.val % p^n : ℕ) : ℚ) + (p : ℚ)^n * ((a.val / p^n : ℕ) : ℚ) = (a.val : ℚ) := by
    exact_mod_cast Nat.mod_add_div a.val (p^n)
  have hscale : (p : ℚ) * ((a.val : ℚ) / (p : ℚ)^(n+1)) = (a.val : ℚ) / (p : ℚ)^n := by
    rw [pow_succ (p : ℚ) n]
    field_simp [hp]
  have hq : (a.val : ℚ) / (p : ℚ)^n =
      ((a.val % p^n : ℕ) : ℚ) / (p : ℚ)^n + ((a.val / p^n : ℕ) : ℤ) := by
    rw [Int.cast_natCast]
    field_simp [hp]
    linear_combination -ht
  rw [hval, hscale, hq, symbolAt_add_int]

private def sampledCusp (p n a : ℕ) : ℚ := (a : ℚ)/(p : ℚ)^n

/-- The rational cusp at a finer residue, expressed in terms of its parent and new digit. -/
theorem residueChild_fraction (n : ℕ) (a : Fin (p^n)) (j : Fin p) :
    ((residueChildren p n (a,j)).val : ℚ) / (p : ℚ)^(n+1) =
      (((a.val : ℚ)/(p : ℚ)^n) + j.val)/p := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [residueChildren_val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp [hp]

private theorem sampledCusp_child (n : ℕ) (a : Fin (p^n)) (j : Fin p) :
    sampledCusp p (n+1) (residueChildren p n (a,j)).val =
      (sampledCusp p n a.val + j.val)/p :=
  residueChild_fraction n a j

private theorem sampledCusp_p_mul_child (n : ℕ) (a : Fin (p^n)) (j : Fin p) :
    (p : ℚ) * sampledCusp p (n+1) (residueChildren p n (a,j)).val =
      sampledCusp p n a.val + j.val := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sampledCusp_child]
  field_simp [hp]

/-- The classical unit-root-stabilized mass of a residue cylinder. -/
def ordinarySymbolMass (N : ℕ) (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p])
    (α : ℤ_[p]ˣ) (n : ℕ) (a : Fin (p^n)) : ℤ_[p] :=
  ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p])^n *
    (symbolAt N φ (((a.val : ℚ)/(p : ℚ)^n)) -
      ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * symbolAt N φ ((p : ℚ) * ((a.val : ℚ)/(p : ℚ)^n)))

/-- At depth zero the residue cylinder is the whole domain, not only the units. -/
theorem ordinarySymbolMass_depthZero (N : ℕ)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p])
    (α : ℤ_[p]ˣ) (r : Fin (p ^ 0)) :
    ordinarySymbolMass N φ α 0 r =
      (1 - ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * symbolAt N φ 0 := by
  have hr : r.val = 0 := Nat.lt_one_iff.mp (by simpa only [pow_zero] using r.isLt)
  simp [ordinarySymbolMass, hr, sub_mul]

/-- The test function for the trivial character of the units, extended by zero. -/
def unitIndicator : C(ℤ_[p], ℤ_[p]) :=
  cylinderIndicator 0 ⟨0, pow_pos (Fact.out : p.Prime).pos 0⟩ -
    cylinderIndicator 1 ⟨0, pow_pos (Fact.out : p.Prime).pos 1⟩

open scoped Classical in
theorem unitIndicator_apply (x : ℤ_[p]) :
    unitIndicator x = if IsUnit x then 1 else 0 := by
  have hzero : cylinderIndicator 0 ⟨0, pow_pos (Fact.out : p.Prime).pos 0⟩ x = 1 := by
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [cylinderIndicator_apply, ite_eq_left (Subsingleton.elim _ _)]
  have hmod : PadicInt.toZModPow 1 x = 0 ↔ ¬ IsUnit x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one,
      ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.mem_maximalIdeal]
    rfl
  rw [unitIndicator, ContinuousMap.sub_apply, hzero, cylinderIndicator_apply]
  simp only [Nat.cast_zero]
  by_cases h : IsUnit x
  · rw [ite_eq_left h, ite_eq_right (fun he ↦ hmod.mp he h), sub_zero]
  · rw [ite_eq_right h, ite_eq_left (hmod.mpr h), sub_self]

/-- On the unit locus the trivial-character value has two unit-root factors.
This is an identity for the symbol measure, not an L-value interpolation theorem. -/
theorem ordinarySymbolMeasure_units_mass {N : ℕ}
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p])
    (α : ℤ_[p]ˣ) (μ : D(ℤ_[p], ℤ_[p]))
    (hμ : ∀ n r, μ (cylinderIndicator n r) = ordinarySymbolMass N φ α n r) :
    μ unitIndicator =
      (1 - ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))^2 * symbolAt N φ 0 := by
  rw [unitIndicator, map_sub, hμ, hμ, ordinarySymbolMass_depthZero]
  simp [ordinarySymbolMass]
  ring

private theorem ordinarySymbolMass_refine {N : ℕ} (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p]) (a : ℤ_[p])
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = a * φ s)
    (α : ℤ_[p]ˣ) (hα : (α : ℤ_[p])^2 - a * (α : ℤ_[p]) + p = 0)
    (n : ℕ) (r : Fin (p^n)) :
    ordinarySymbolMass N φ α n r =
      ∑ j : Fin p, ordinarySymbolMass N φ α (n+1) (residueChildren p n (r,j)) := by
  let A : ℤ_[p] := α
  let B : ℤ_[p] := ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hAB : A * B = 1 := by simp [A, B]
  have hBA : B * A = 1 := by rw [mul_comm, hAB]
  have ha : a = A + (p : ℤ_[p])*B := calc
    a = (a * A)*B := by rw [mul_assoc, hAB, mul_one]
    _ = (A^2 + p)*B := by
      congr 1
      change a * (α : ℤ_[p]) = (α : ℤ_[p])^2 + p
      linear_combination -hα
    _ = _ := by rw [add_mul, pow_two, mul_assoc, hAB, mul_one]
  let q := sampledCusp p n r.val
  let F := symbolAt N φ
  have hS : (∑ j : Fin p, F (sampledCusp p (n+1) (residueChildren p n (r,j)).val)) =
      a * F q - F ((p : ℚ)*q) := by
    simpa only [sampledCusp_child, q, F] using symbolAt_Hecke_digit_sum hcop φ a hφ q
  have hshift (j : Fin p) : F ((p : ℚ)*sampledCusp p (n+1) (residueChildren p n (r,j)).val) = F q := by
    rw [sampledCusp_p_mul_child]
    simpa only [F, q, Int.cast_natCast] using symbolAt_add_int N φ q (j.val : ℤ)
  symm
  calc
    _ = ∑ j : Fin p,
        B^(n+1) * (F (sampledCusp p (n+1) (residueChildren p n (r,j)).val) - B * F q) := by
      change ∑ j : Fin p, B^(n+1) *
        (F (sampledCusp p (n+1) (residueChildren p n (r,j)).val) -
          B * F ((p : ℚ)*sampledCusp p (n+1) (residueChildren p n (r,j)).val)) = _
      simp only [hshift]
    _ = B^(n+1) * (a * F q - F ((p : ℚ)*q) - (p : ℤ_[p])*(B*F q)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hS,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = B^(n+1) * (A * F q - F ((p : ℚ)*q)) := by rw [ha]; ring
    _ = B^n * ((B*A) * F q - B * F ((p : ℚ)*q)) := by rw [pow_succ]; ring
    _ = _ := by rw [hBA, one_mul]; rfl

/-- The ordinary integral eigensymbol determines its unique bounded
Mathlib p-adic measure, with the classical unit-root cylinder values.
The measure is on all of `ℤ_[p]`. The ordinary Mellin transform instead
tests against characters on the units extended by zero; see
`unitIndicator` and `ordinarySymbolMeasure_units_mass` for the trivial
character and its distinct value. -/
theorem existsUnique_ordinarySymbolMeasure {N : ℕ} (hcop : Nat.Coprime N p)
    (φ : WeightTwoSymbols (Gamma0Projective N) →ₗ[ℤ] ℤ_[p]) (a : ℤ_[p]ˣ)
    (hφ : ∀ s, φ (weightTwoHecke N p (Fact.out : p.Prime).pos hcop s) = (a : ℤ_[p]) * φ s) :
    ∃! μ : D(ℤ_[p], ℤ_[p]), ∃ α : ℤ_[p]ˣ,
      (α : ℤ_[p])^2 - (a : ℤ_[p]) * (α : ℤ_[p]) + p = 0 ∧
      ∀ n r, μ (cylinderIndicator n r) = ordinarySymbolMass N φ α n r := by
  obtain ⟨α, hα, huniq⟩ := existsUnique_ordinaryUnitRoot a
  obtain ⟨μ, hμ, hμuniq⟩ := existsUnique_measure_of_residue_masses (ordinarySymbolMass N φ α)
    (ordinarySymbolMass_refine hcop φ a hφ α hα)
  refine ⟨μ, ⟨α, hα, hμ⟩, ?_⟩
  rintro ν ⟨β, hβ, hν⟩
  rw [huniq β hβ] at hν
  exact hμuniq ν hν

end TruthMines.Core.NumberTheory.EllipticArithmetic.OrdinarySymbolMeasure
