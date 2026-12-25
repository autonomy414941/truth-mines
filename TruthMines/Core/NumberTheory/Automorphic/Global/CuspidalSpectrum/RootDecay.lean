/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.SiegelIntersection
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.Height
public import TruthMines.Core.NumberTheory.Arith.Thesis.Growth
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Growth

/-! # Product formula estimates for roots in the genuine adelic dual lattice -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open NumberField Matrix Set
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K]

private theorem moduleCenter_local_ge_one (s : ℝ) (hs : 0≤s) (v : Place K) :
    1≤v.moduleCharacter ((moduleCenter K s) v).val := by
  cases v with
  | fin w => simp [moduleCenter,realCenter_eval_fin]
  | inf w =>
    have hD : 0<(Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
    rw [moduleCenter,realCenter_eval_inf,Place.moduleCharacter_def]
    change 1≤‖algebraMap ℝ (Place.inf w).Completion (Real.exp (s/Module.finrank ℚ K))‖ ^ _
    rw [norm_algebraMap',Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact one_le_pow₀ (Real.one_le_exp_iff.2 (div_nonneg hs hD.le))

private theorem moduleCenter_local_le_one (s : ℝ) (hs : s≤0) (v : Place K) :
    v.moduleCharacter ((moduleCenter K s) v).val≤1 := by
  cases v with
  | fin w => simp [moduleCenter,realCenter_eval_fin]
  | inf w =>
    have hD : 0<(Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
    rw [moduleCenter,realCenter_eval_inf,Place.moduleCharacter_def]
    change ‖algebraMap ℝ (Place.inf w).Completion (Real.exp (s/Module.finrank ℚ K))‖ ^ _≤1
    rw [norm_algebraMap',Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hs hD.le))

/-- The product height of the actual positive real module center. -/
theorem moduleCenter_height (s : ℝ) :
    (Idele.toAdele (moduleCenter K s)).height=max 1 (Real.exp s) := by
  by_cases hs : 0≤s
  · rw [max_eq_right (Real.one_le_exp_iff.2 hs),← moduleCenter_module (K:=K) s,
      Adele.height,Idele.moduleCharacter_def]
    exact finprod_congr fun v=>max_eq_right (moduleCenter_local_ge_one s hs v)
  · have hs' : s≤0 := (lt_of_not_ge hs).le
    rw [max_eq_left (Real.exp_le_one_iff.2 hs'),Adele.height]
    exact (finprod_congr (g:=fun _ : Place K=>(1:ℝ))
      fun v=>max_eq_left (moduleCenter_local_le_one s hs' v)).trans finprod_one

theorem moduleCenter_neg (s : ℝ) :
    moduleCenter K (-s)=(moduleCenter K s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [←moduleCenter_add,add_neg_cancel,moduleCenter_zero]

/-- A nonzero rational scalar has the product-formula module of its
split-center scaling as a lower bound for the full adelic height. -/
theorem scaledRational_height_ge (a : K) (ha : a≠0) (s : ℝ) :
    Real.exp s≤(Idele.toAdele (moduleCenter K s)*algebraMap K (Adele K) a).height := by
  have h := moduleCharacter_le_height_toAdele (moduleCenter K s*Idele.diag (Units.mk0 a ha))
  rw [map_mul,Idele.moduleCharacter_diag,mul_one,moduleCenter_module] at h
  exact h

/-- Uniformly lower-bounded root exponents preserve a fixed fraction
of the original adelic scalar height, including at zero. -/
theorem scaledRational_height_control (a : K) (s C : ℝ) (hC : 0≤C) (hs : -C≤s) :
    (algebraMap K (Adele K) a).height≤Real.exp C*
      (Idele.toAdele (moduleCenter K s)*algebraMap K (Adele K) a).height := by
  have he : algebraMap K (Adele K) a =
      Idele.toAdele (moduleCenter K (-s))*(Idele.toAdele (moduleCenter K s)*algebraMap K (Adele K) a) := by
    rw [←mul_assoc,←map_mul,←moduleCenter_add,neg_add_cancel,moduleCenter_zero,map_one,one_mul]
  calc
    _ ≤ (Idele.toAdele (moduleCenter K (-s))).height*
        (Idele.toAdele (moduleCenter K s)*algebraMap K (Adele K) a).height := by
      nth_rw 1 [he]
      exact Adele.height_mul _ _
    _ ≤ _ := by
      rw [moduleCenter_height]
      exact mul_le_mul_of_nonneg_right (max_le (Real.one_le_exp_iff.2 hC)
        (Real.exp_le_exp.mpr (by linarith))) (Adele.height_pos _).le


/-- The dual of the standard upper unipotent coordinate space is
indexed by the actual positive roots. -/
abbrev PositiveRoot (r : ℕ) := PatternUnipotent.Index (Pattern.full (r+1))

/-- A nonzero dual root coordinate crosses the specified simple-root cut. -/
def CrossesCut {r : ℕ} (k : Fin r) (ξ : PositiveRoot r→K) : Prop :=
  ∃ α : PositiveRoot r, α.val.1 ≤ k.castSucc ∧ k.succ ≤ α.val.2 ∧ ξ α ≠ 0

/-- A maximal adjacent logarithmic module gap dominates all other gaps. -/
def IsMaxGap {r : ℕ} (s : Fin (r+1)→ℝ) (k : Fin r) : Prop :=
  ∀ j : Fin r, s j.castSucc-s j.succ ≤ s k.castSucc-s k.succ

def rootExponent {r : ℕ} (s : Fin (r+1)→ℝ) (α : PositiveRoot r) : ℝ :=
  s α.val.1-s α.val.2

/-- The simple-root product from Goldfeld–Jacquet, in idelic module
coordinates. -/
def chamberBeta {r : ℕ} (s : Fin (r+1)→ℝ) : ℝ :=
  ∏ k : Fin r,Real.exp (s k.castSucc-s k.succ)

theorem chamberBeta_pos {r : ℕ} (s : Fin (r+1)→ℝ) : 0<chamberBeta s :=
  Finset.prod_pos fun _ _=>Real.exp_pos _

theorem chamberBeta_eq_exp {r : ℕ} (s : Fin (r+1)→ℝ) :
    chamberBeta s=Real.exp (s 0-s (Fin.last r)) := by
  rw [chamberBeta,←Real.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc s,Fin.sum_univ_succ s]

/-- On the actual dual coordinate space, the split diagonal conjugation
scales the lower triangular root coordinate by its positive root. -/
def scaledDualRoot {r : ℕ} (s : Fin (r+1)→ℝ) (ξ : PositiveRoot r→K) :
    PositiveRoot r→Adele K :=
  fun α=>Idele.toAdele (moduleCenter K (rootExponent s α))*algebraMap K (Adele K) (ξ α)

def vectorHeight {I : Type*} [Fintype I] (x : I→Adele K) : ℝ :=
  ∏ i,(x i).height

theorem vectorHeight_pos {I : Type*} [Fintype I] (x : I→Adele K) :
    0<vectorHeight x := Finset.prod_pos fun i _=>(x i).height_pos

private theorem vectorHeight_coord_le {I : Type*} [Fintype I] (x : I→Adele K) (i : I) :
    (x i).height ≤ vectorHeight x := by
  unfold vectorHeight
  rw [← Finset.mul_prod_erase Finset.univ (fun j=>(x j).height) (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (x i).height_pos.le
    (Finset.one_le_prod₀ fun j _=>(x j).one_le_height)

/-- A single nonzero dual coordinate crossing a given cut has enough
global height to absorb that cut's root module. A uniform negative
chamber slack is harmless. -/
theorem beta_le_scaledRootHeight {r : ℕ} (s : Fin (r+1)→ℝ) (c : ℝ)
    (hch : ∀ i j : Fin (r+1),i.val+1=j.val → c ≤ s i-s j)
    (cut : Fin r) (hcut : IsMaxGap s cut)
    (ξ : PositiveRoot r→K) (hξ : CrossesCut cut ξ) :
    let A := (r+1:ℕ)*((max 0 (-c)):ℝ)
    chamberBeta s ≤ (Real.exp (2*A)*vectorHeight (scaledDualRoot s ξ))^r := by
  dsimp only
  let A : ℝ := (r+1:ℕ)*max 0 (-c)
  have hrev : ∀ i j : Fin (r+1), i ≤ j → s j-s i ≤ A := by
    intro i j h
    exact chamber_reverse_bound s c (max 0 (-c)) (le_max_left _ _) (le_max_right _ _) hch h
  calc
    chamberBeta s ≤ ∏ k : Fin r, Real.exp (2*A)*vectorHeight (scaledDualRoot s ξ) := by
      unfold chamberBeta
      apply Finset.prod_le_prod₀
      · intro k _
        exact (Real.exp_pos _).le
      · intro k _
        obtain ⟨α,ha,hb,hne⟩ := hξ
        have hgap : s k.castSucc-s k.succ ≤ 2*A+rootExponent s α :=
          (hcut k).trans (by dsimp [rootExponent]; linarith [hrev _ _ ha,hrev _ _ hb])
        calc
          _ ≤ Real.exp (2*A+rootExponent s α) := Real.exp_le_exp.mpr hgap
          _ = Real.exp (2*A)*Real.exp (rootExponent s α) := Real.exp_add _ _
          _ ≤ Real.exp (2*A)*(scaledDualRoot s ξ α).height :=
            mul_le_mul_of_nonneg_left (scaledRational_height_ge (ξ α) hne _) (Real.exp_pos _).le
          _ ≤ _ := mul_le_mul_of_nonneg_left (vectorHeight_coord_le _ α) (Real.exp_pos _).le
    _ = _ := by simp [A]

/-- The combined height of the unscaled rational dual tuple is
uniformly controlled by the scaled tuple, even when some coordinates
vanish. -/
theorem rationalRootHeight_le_scaled {r : ℕ} (s : Fin (r+1)→ℝ) (c : ℝ)
    (hch : ∀ i j : Fin (r+1),i.val+1=j.val → c ≤ s i-s j)
    (ξ : PositiveRoot r→K) :
    let A := (r+1:ℕ)*((max 0 (-c)):ℝ)
    vectorHeight (diagVec (PositiveRoot r) K ξ) ≤
      (Real.exp A)^(Fintype.card (PositiveRoot r))*vectorHeight (scaledDualRoot s ξ) := by
  dsimp only
  let A : ℝ := (r+1:ℕ)*max 0 (-c)
  have hA : 0 ≤ A := by positivity
  have hrev : ∀ i j : Fin (r+1), i ≤ j → s j-s i ≤ A := by
    intro i j h
    exact chamber_reverse_bound s c (max 0 (-c)) (le_max_left _ _) (le_max_right _ _) hch h
  unfold vectorHeight
  calc
    _ ≤ ∏ α : PositiveRoot r,Real.exp A*(scaledDualRoot s ξ α).height := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact (Adele.height_pos _).le
      · intro α _
        have hle : -A ≤ rootExponent s α := by
          have hh := hrev α.val.1 α.val.2 (le_of_lt (show α.val.1 < α.val.2 from α.property))
          dsimp [rootExponent]
          linarith
        exact scaledRational_height_control (ξ α) _ A hA hle
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [A]

/-- The actual weighted decay estimate for a family of Schwartz–Bruhat
tests, on dual tuples whose support meets the maximal-gap simple cut.
It requires only a uniform seminorm bound of order r*m+3. -/
theorem dualRoot_decay_bound {r m : ℕ} (c C : ℝ) (hC : 0 ≤ C)
    (F : Set ((PositiveRoot r→Adele K)→ℂ))
    (hF : ∀ f∈F,∀ z,(∏ α : PositiveRoot r,(z α).height^(r*m+3))*‖f z‖ ≤ C) :
    ∃ E≥0, ∀ f∈F,∀ s : Fin (r+1)→ℝ,
      (∀ i j : Fin (r+1), i.val+1=j.val → c ≤ s i-s j) →
      ∀ cut : Fin r, IsMaxGap s cut → ∀ ξ : PositiveRoot r→K, CrossesCut cut ξ →
        ‖f (scaledDualRoot s ξ)‖ ≤ E*(chamberBeta s^m)⁻¹*
          (vectorHeight (diagVec (PositiveRoot r) K ξ)^3)⁻¹ := by
  let A : ℝ := (r+1:ℕ)*max 0 (-c)
  let D := (Real.exp (2*A))^(r*m)*(Real.exp A)^(Fintype.card (PositiveRoot r)*3)
  refine ⟨D*C,by positivity,?_⟩
  intro f hf s hs cut hcut ξ hξ
  let P := vectorHeight (scaledDualRoot s ξ)
  let Q := vectorHeight (diagVec (PositiveRoot r) K ξ)
  have hp : 0<P := vectorHeight_pos _
  have hq : 0<Q := vectorHeight_pos _
  have hb := beta_le_scaledRootHeight s c hs cut hcut ξ hξ
  change chamberBeta s ≤ (Real.exp (2*A)*P)^r at hb
  have hheight := rationalRootHeight_le_scaled s c hs ξ
  change Q ≤ (Real.exp A)^(Fintype.card (PositiveRoot r))*P at hheight
  have hβm := pow_le_pow_left₀ (chamberBeta_pos s).le hb m
  have hQ3 := pow_le_pow_left₀ hq.le hheight 3
  rw [←pow_mul,mul_pow] at hβm
  rw [mul_pow,←pow_mul] at hQ3
  have hre : chamberBeta s^m*Q^3 ≤ D*P^(r*m+3) := by
    calc
      _ ≤ ((Real.exp (2*A))^(r*m)*P^(r*m))*
        ((Real.exp A)^(Fintype.card (PositiveRoot r)*3)*P^3) :=
        mul_le_mul hβm hQ3 (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; dsimp [D]; ring
  have hscl := hF f hf (scaledDualRoot s ξ)
  rw [Finset.prod_pow] at hscl
  change P^(r*m+3)*‖f (scaledDualRoot s ξ)‖ ≤ C at hscl
  have hfin : chamberBeta s^m*Q^3*‖f (scaledDualRoot s ξ)‖ ≤ D*C := by
    exact (mul_le_mul_of_nonneg_right hre (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hscl (by positivity))
  have H : 0<chamberBeta s^m*Q^3 := mul_pos (pow_pos (chamberBeta_pos s) _) (pow_pos hq _)
  rw [mul_comm] at hfin
  have hh := (le_div_iff₀ H).2 hfin
  rw [div_eq_mul_inv,mul_inv] at hh
  simpa [mul_assoc] using hh

private theorem summable_rootHeight_invCube {r : ℕ} :
    Summable (fun ξ : PositiveRoot r→K=>(vectorHeight (diagVec (PositiveRoot r) K ξ)^3)⁻¹) := by
  convert (summable_vectorDecay (I:=PositiveRoot r) (K:=K)) using 1
  funext ξ
  unfold vectorHeight vectorDecay vectorDecayPow
  rw [←Finset.prod_pow,←Finset.prod_inv_distrib]

/-- Weighted-uniform form of Goldfeld–Jacquet's dual-root lattice
decay lemma: actual rational root tuples crossing the maximal-gap cut have a
rapidly decreasing absolutely convergent sum in the positive chamber. -/
theorem dualRoot_latticeSum_decay {r m : ℕ} (c C : ℝ) (hC : 0 ≤ C)
    (F : Set ((PositiveRoot r→Adele K)→ℂ))
    (hF : ∀ f∈F,∀ z,(∏ α : PositiveRoot r,(z α).height^(r*m+3))*‖f z‖ ≤ C) :
    ∃ E ≥ 0, ∀ f∈F,∀ s : Fin (r+1)→ℝ,
      (∀ i j : Fin (r+1),i.val+1=j.val → c ≤ s i-s j) →
      ∀ cut : Fin r, IsMaxGap s cut →
      Summable (fun ξ : PositiveRoot r→K=>
        ‖if CrossesCut cut ξ then f (scaledDualRoot s ξ) else 0‖) ∧
      ‖∑' ξ : PositiveRoot r→K,if CrossesCut cut ξ then f (scaledDualRoot s ξ) else 0‖ ≤
        E*(chamberBeta s^m)⁻¹ := by
  obtain ⟨E,hE,hdec⟩ := dualRoot_decay_bound (r:=r) (m:=m) c C hC F hF
  let q : (PositiveRoot r→K)→ℝ := fun ξ=>(vectorHeight (diagVec (PositiveRoot r) K ξ)^3)⁻¹
  have hq : ∀ ξ,0 ≤ q ξ := fun ξ=>inv_nonneg.mpr (pow_nonneg (vectorHeight_pos _).le _)
  have hsum : Summable q := summable_rootHeight_invCube
  have hpos : 0 ≤ ∑' ξ,q ξ := tsum_nonneg hq
  refine ⟨E*(∑' ξ,q ξ),mul_nonneg hE hpos,?_⟩
  intro f hf s hs cut hcut
  let A := E*(chamberBeta s^m)⁻¹
  let g : (PositiveRoot r→K)→ℂ := fun ξ=>if CrossesCut cut ξ then f (scaledDualRoot s ξ) else 0
  have hA : 0 ≤ A := mul_nonneg hE (inv_nonneg.mpr (pow_nonneg (chamberBeta_pos s).le _))
  have hg : ∀ ξ,‖g ξ‖ ≤ A*q ξ := by
    intro ξ
    by_cases h : CrossesCut cut ξ
    · simpa [g,h,A,q] using hdec f hf s hs cut hcut ξ h
    · simp [g,h]
      exact mul_nonneg hA (hq ξ)
  have hdom : Summable (fun ξ=>A*q ξ) := hsum.mul_left A
  have hsg : Summable (fun ξ=>‖g ξ‖) := hdom.of_nonneg_of_le (fun _=>norm_nonneg _) hg
  refine ⟨hsg,?_⟩
  change ‖∑' ξ,g ξ‖ ≤ _
  calc
    _ ≤ ∑' ξ,‖g ξ‖ := norm_tsum_le_tsum_norm hsg
    _ ≤ ∑' ξ,A*q ξ := hsg.tsum_le_tsum hg hdom
    _ = _ := by rw [tsum_mul_left]; dsimp [A]; ring

theorem schwartzBruhat_dualRoot_latticeSum_decay {r m : ℕ} (c : ℝ)
    (f : (PositiveRoot r→Adele K)→ℂ) (hf : f∈SchwartzBruhat (PositiveRoot r) K) :
    ∃ E ≥ 0, ∀ s : Fin (r+1)→ℝ,
      (∀ i j : Fin (r+1),i.val+1=j.val → c ≤ s i-s j) →
      ∀ cut : Fin r, IsMaxGap s cut →
      Summable (fun ξ : PositiveRoot r→K=>
        ‖if CrossesCut cut ξ then f (scaledDualRoot s ξ) else 0‖) ∧
      ‖∑' ξ : PositiveRoot r→K,if CrossesCut cut ξ then f (scaledDualRoot s ξ) else 0‖ ≤
        E*(chamberBeta s^m)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := schwartzBruhat_heightBound (r*m+3) hf
  obtain ⟨E,hE,h⟩ := dualRoot_latticeSum_decay (r:=r) (m:=m) c C hC {f} (by
    intro g hg
    have hg' : g=f := hg
    subst g
    exact hb)
  exact ⟨E,hE,h f (Set.mem_singleton _)⟩
end TruthMines.Core.NumberTheory.Automorphic.Global
