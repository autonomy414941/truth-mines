import TruthMines.Results.CuspidalDensity.Solution
import TruthMines.Results.CuspidalDensity.Inverse
import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.CompletedContour
import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Weight
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.Finsupp.Order

/-!
# A family of actual Dirichlet functions

An auxiliary test of the hypotheses of the analytic theorem, including
infinite Euler logarithms, the diagonal pole, ramified primes and the
two weights in the functional equation. We take all nonprincipal
primitive characters at the same (variable) modulus. Coarse growth
exponents suffice to test the hypotheses. We use no zero location
theorem.
-/

open TruthMines.Results.CuspidalDensity
open TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open Finset Complex Filter DirichletCharacter ArithmeticFunction
open scoped ComplexConjugate Classical Topology
noncomputable section
namespace CharacterTest

/-! ## The coordinate of index j has size j+2 -/

def wt (a : Mode) : ℕ := a.prod fun i k => (i+2)^k

lemma wt_eq (a : Mode) (i : ℕ) :
    wt a = (i+2)^(a i) * wt (a.erase i) := by
  conv_lhs => rw [← Finsupp.single_add_erase i a]
  unfold wt
  rw [Finsupp.prod_add_index' (by simp) (by intros; exact pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]

lemma wt_pos (a : Mode) : 0 < wt a := by
  unfold wt Finsupp.prod
  exact Finset.prod_pos fun i _ => by positivity

lemma coord_le (a : Mode) (i : ℕ) : (i+2)^(a i) ≤ wt a := by
  rw [wt_eq a i]
  exact Nat.le_mul_of_pos_right _ (wt_pos _)

lemma index_le (a : Mode) (i : ℕ) (hi : a i ≠ 0) : i + 2 ≤ wt a :=
  (Nat.le_self_pow hi _).trans (coord_le a i)

def scale : Scale where
  size := wt
  unit := by simp [wt]
  mul _ _ := Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)
  large a ha := by
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ha
    exact lt_of_lt_of_le (by omega : 1 < i+2) (index_le a i (Finsupp.mem_support_iff.mp hi))
  locallyFinite n := by
    let P := {a : Mode // wt a ≤ n}
    have hl (a : P) (i : ℕ) : a.val i < n :=
      (Nat.lt_two_pow_self (n := a.val i)).trans_le
        ((Nat.pow_le_pow_left (by omega : 2 ≤ i+2) _).trans
          ((coord_le a.val i).trans a.property))
    let f : P → Fin n → Fin n := fun a i => ⟨a.val i, hl a i⟩
    have hz (a : P) (i : ℕ) (hi : ¬ i < n) : a.val i = 0 := by
      by_contra h
      have := (index_le a.val i h).trans a.property
      omega
    have hf : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      ext i
      by_cases hi : i < n
      · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
      rw [hz _ i hi,hz _ i hi]
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-! ## Absolute exponentiation indexed by multiplicities -/

def dom (n : ℕ) : Set Mode := {a | ∀ i, n ≤ i → a i = 0}

def splitAt (n : ℕ) : (ℕ × dom n) ≃ dom (n+1) where
  toFun x := ⟨Finsupp.single n x.1 + x.2.val, by
    intro i hi
    simp [show i ≠ n by omega, x.2.property i (by omega)]⟩
  invFun a := (a.val n, ⟨a.val.erase n, by
    intro i hi
    by_cases h : i = n
    · simp [h]
    simp [h,a.property i (by omega)]⟩)
  left_inv x := by
    apply Prod.ext
    · simp [x.2.property n le_rfl]
    apply Subtype.ext
    ext i
    by_cases hi : i = n
    · simp [hi, x.2.property n le_rfl]
    simp [hi]
  right_inv a := by
    apply Subtype.ext
    exact Finsupp.single_add_erase _ _

def series (c : ℕ → ℂ) (a : Mode) : ℂ := mass a * monomial c a

set_option maxHeartbeats 600000 in
theorem exp_sum (c : ℕ → ℂ) (n : ℕ) :
    HasSum (fun a : dom n => series c a.val) (exp (∑ i ∈ range n, c i)) := by
  induction n with
  | zero =>
    have hz (a : dom 0) : a.val = 0 := Finsupp.ext fun i => a.property i (Nat.zero_le _)
    let z : dom 0 := ⟨0,by simp [dom]⟩
    have he (a : dom 0) : a = z := Subtype.ext (hz a)
    rw [range_zero,sum_empty,exp_zero]
    exact (hasSum_ite_eq z (1:ℂ)).congr_fun fun x => by rw [ite_eq_left (he x)]; simp [series, hz x]
  | succ n ih =>
    have he : HasSum (fun m : ℕ => c n ^ m / (m.factorial : ℂ)) (exp (c n)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    rw [← (splitAt n).hasSum_iff, sum_range_succ, add_comm _ (c n), Complex.exp_add]
    have he1 := he.summable.norm
    have he2 := ih.summable.norm
    have hmul := summable_mul_of_summable_norm he1 he2
    have hp := he.mul ih hmul
    refine hp.congr_fun ?_
    intro x
    change series c (Finsupp.single n x.1 + x.2.val) = _
    rw [series, series, mass_split (x.2.property n le_rfl), monomial_add,
      show monomial c (Finsupp.single n x.1) = c n ^ x.1 from
        Finsupp.prod_single_index (by simp), ofReal_mul, ofReal_inv, ofReal_natCast]
    ring

lemma ofReal_norm_series (c : ℕ → ℂ) (a : Mode) :
    (‖series c a‖ : ℂ) = series (fun i => ‖c i‖) a := by
  simp only [series,monomial,Finsupp.prod,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (mass_pos _), norm_prod, norm_pow, ofReal_mul,
    ofReal_prod,ofReal_pow]

theorem sum_dom (c : ℕ → ℂ) (n : ℕ) :
    HasSum ((dom n).indicator (series c)) (exp (∑ i ∈ range n, c i)) := by
  apply (hasSum_subtype_iff_of_support_subset (s := dom n) Set.support_indicator_subset).mp
  exact (exp_sum c n).congr_fun fun a => Set.indicator_of_mem a.property _

lemma in_dom (a : Mode) (n : ℕ) (h : wt a ≤ n) : a ∈ dom n := by
  intro i hi
  by_contra h'
  have := index_le a i h'
  omega

theorem sum_abs (c : ℕ → ℂ) (hc : Summable c) :
    Summable fun a => ‖series c a‖ := by
  refine summable_of_sum_le (c := Real.exp (∑' i, ‖c i‖)) (fun _ => norm_nonneg _) ?_
  intro U
  let n := U.sup wt
  have hs : HasSum ((dom n).indicator (fun a => ‖series c a‖))
      (Real.exp (∑ i ∈ range n, ‖c i‖)) := by
    apply Complex.hasSum_ofReal.mp
    rw [ofReal_exp,ofReal_sum]
    refine (sum_dom (fun i => ‖c i‖) n).congr_fun fun a => ?_
    by_cases ha : a ∈ dom n
    · simpa only [Set.indicator_of_mem ha] using ofReal_norm_series c a
    simp only [Set.indicator_of_notMem ha,ofReal_zero]
  have hle := hs.summable.sum_le_tsum U
    (fun i _ => Set.indicator_nonneg (fun i _ => norm_nonneg _) i)
  rw [hs.tsum_eq] at hle
  refine le_trans ?_ (hle.trans (Real.exp_le_exp.mpr
    (hc.norm.sum_le_tsum _ (fun i _ => norm_nonneg _))))
  exact le_of_eq (sum_congr rfl fun a ha =>
    (Set.indicator_of_mem (in_dom a n (Finset.le_sup ha)) (fun i => ‖series c i‖)).symm)

theorem sum_exp (c : ℕ → ℂ) (hc : Summable c) :
    HasSum (series c) (exp (∑' i, c i)) := by
  let F := fun n => (dom n).indicator (series c)
  have hs := sum_abs c hc
  have hh : Tendsto (fun n => ∑' a, F n a) atTop (𝓝 (∑' a, series c a)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun a => ?_) (Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (wt a)] with n hn
      exact (Set.indicator_of_mem (in_dom a n hn) _).symm
    · intro n a
      by_cases ha : a ∈ dom n <;> simp [F,ha]
  have he : Tendsto (fun n => ∑' a, F n a) atTop (𝓝 (exp (∑' i, c i))) := by
    simpa only [F,(sum_dom c _).tsum_eq] using hc.hasSum.tendsto_sum_nat.cexp
  rw [← tendsto_nhds_unique hh he]
  exact hs.of_norm.hasSum

/-! ## Euler logarithms of the family -/

lemma monomial_pair (u v : ℕ → ℂ) (s : ℂ) (a : Mode) :
    monomial (fun j => u j * conj (v j) * ((j+2 : ℕ) : ℂ) ^ (-s)) a =
      monomial u a * conj (monomial v a) * (scale.size a : ℂ)^(-s) := by
  have hp (i k : ℕ) :
      (scale.size (Finsupp.single i k) : ℂ)^(-s) = (((i+2 : ℕ):ℂ)^(-s))^k := by
    change (wt (Finsupp.single i k) : ℂ) ^ (-s) = _
    rw [wt,Finsupp.prod_single_index (by simp),Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]
  induction a using Finsupp.induction with
  | zero => simp [scale,wt]
  | single_add i k a _ _ ih =>
    rw [monomial_add,ih,monomial_add u,monomial_add v,map_mul,size_power,hp]
    have hm (f : ℕ → ℂ) : monomial f (Finsupp.single i k) = f i ^ k :=
      Finsupp.prod_single_index (by simp)
    simp only [hm,mul_pow,map_pow]
    ring

theorem series_pair (u v : ℕ → ℂ) (s : ℂ) (a : Mode) :
    series (fun j => u j * conj (v j) * ((j+2 : ℕ) : ℂ) ^ (-s)) a =
    pairTerm scale u v s a := by
  rw [series,monomial_pair,pairTerm]
  ring

lemma geom {s : ℂ} (hs : 1 < s.re) :
    Summable fun j : ℕ => ‖((j+2 : ℕ) : ℂ) ^ (-s)‖ := by
  have hh := (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective
    (i := fun j : ℕ => j+2) (fun _ _ h => Nat.add_right_cancel h)
  exact hh.congr (fun j => by
    simp only [Function.comp_apply,← ofReal_natCast (j+2),norm_cpow_eq_rpow_re_of_pos
      (by positivity : (0:ℝ) < (↑(j+2 : ℕ):ℝ)),neg_re])

variable {q : ℕ}

def b (n : ℕ) : ℝ := vonMangoldt n / Real.log n

lemma b_nonneg (j : ℕ) : 0 ≤ b (j+2) :=
  div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by norm_cast; omega))

lemma b_le (j : ℕ) : b (j+2) ≤ 1 :=
  (div_le_one (Real.log_pos (by norm_cast; omega))).mpr vonMangoldt_le_log

def coord (χ : DirichletCharacter ℂ q) (j : ℕ) : ℂ :=
  χ (j+2 : ℕ) * (Real.sqrt (b (j+2)) : ℂ)

lemma coord_le_one (χ : DirichletCharacter ℂ q) (j : ℕ) : ‖coord χ j‖ ≤ 1 := by
  rw [coord,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (χ.norm_le_one _)).trans
    (Real.sqrt_le_one.mpr (b_le j))

lemma pair_summable (χ ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable fun j => coord χ j * conj (coord ψ j) * ((j+2 : ℕ) : ℂ) ^ (-s) := by
  apply Summable.of_norm_bounded (geom hs)
  intro j
  rw [norm_mul, norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _)
    (coord_le_one ψ j)).trans (coord_le_one χ j))

lemma coord_mul (χ ψ : DirichletCharacter ℂ q) (j : ℕ) :
    coord χ j * conj (coord ψ j) =
      (χ * ψ⁻¹) (j+2 : ℕ) * (vonMangoldt (j+2) : ℂ) / (Real.log (j+2 : ℕ) : ℂ) := by
  have hs : (Real.sqrt (b (j+2)) : ℂ)^2 = b (j+2) := by
    rw [← ofReal_pow,Real.sq_sqrt (b_nonneg _)]
  rw [coord,coord,map_mul,conj_ofReal,mul_mul_mul_comm,← sq,hs,
    MulChar.mul_apply,← MulChar.star_eq_inv,MulChar.star_apply,Complex.star_def,b,ofReal_div,
    mul_div_assoc]

theorem has_pair [NeZero q] (χ ψ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    HasSum (pairTerm scale (coord χ) (coord ψ) s) (LFunction (χ*ψ⁻¹) s) := by
  let f := fun n : ℕ => (χ*ψ⁻¹) n * (vonMangoldt n : ℂ) / (Real.log n : ℂ)
  let c := fun j => coord χ j * conj (coord ψ j) * ((j+2 : ℕ) : ℂ) ^ (-s)
  have hc : Summable c := pair_summable χ ψ hs
  have ht : LSeries f s = ∑' j, c j := by
    apply HasSum.tsum_eq
    rw [← hasSum_nat_add_iff' 2]
    have hz : ∑ i ∈ range 2, LSeries.term f s i = 0 := by
      simp [sum_range_succ,LSeries.term,f]
    rw [hz,sub_zero]
    apply hc.hasSum.congr_fun
    intro j
    rw [LSeries.term_of_ne_zero (by omega)]
    dsimp only [f,c]
    rw [coord_mul, cpow_neg,div_eq_mul_inv _ (_ ^ _)]
  rw [LFunction_eq_LSeries _ hs,← LSeries_eq_exp_LSeries _ hs]
  change HasSum _ (exp (LSeries f s))
  rw [ht]
  exact (sum_exp c hc).congr_fun fun a => (series_pair _ _ _ _).symm

/-! ## A uniform right-hand majorant -/

def major (δ : ℝ) (a : Mode) : ℝ :=
  4 ^ degree a * mass a / (scale.size a : ℝ) ^ (1 + δ)

lemma major_summable {δ : ℝ} (hδ : 0 < δ) : Summable (major δ) := by
  let s : ℂ := 1 + (δ:ℂ)
  let c := fun j : ℕ => (4:ℂ) * ((j+2 : ℕ):ℂ) ^ (-s)
  have hs : 1 < s.re := by simp [s,hδ]
  have hc : Summable c := ((geom hs).of_norm.mul_left (4:ℂ))
  apply (sum_abs c hc).congr
  intro a
  have he : series c a = pairTerm scale (fun _ => 4) (fun _ => 1) s a := by
    simpa only [map_one,mul_one] using series_pair (fun _ => 4) (fun _ => 1) s a
  have hm : monomial (fun _ => 4) a = (4:ℂ) ^ degree a := by
    simp only [monomial,Finsupp.prod,degree,Finsupp.sum,prod_pow_eq_pow_sum]
  rw [he,pairTerm,hm,show monomial (fun _ => 1) a = 1 by simp [monomial,Finsupp.prod],
    map_one,mul_one,cpow_neg, norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mass_pos _),norm_pow,norm_ofNat,norm_inv,← ofReal_natCast (scale.size a),
    norm_cpow_eq_rpow_re_of_pos (scale.size_cast a)]
  simp only [s,add_re,one_re,ofReal_re,major,div_eq_mul_inv]
  ring

lemma majorizes (χ : DirichletCharacter ℂ q) (δ : ℝ) (a : Mode) :
    diagonalTerm scale (coord χ) δ a ≤ major δ a := by
  have hm : ‖monomial (coord χ) a‖ ≤ 1 := by
    rw [monomial,Finsupp.prod,norm_prod]
    exact prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (coord_le_one χ i)
  have ha := mass_pos a
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hm)

theorem uniform_small (χ : DirichletCharacter ℂ q) {δ T : ℝ} (hδ : 0 < δ)
    (ht : ∑' a, major δ a ≤ T ^ δ) :
    Small scale (coord χ) δ T := by
  have ha := major_summable hδ
  have hd : Summable (diagonalTerm scale (coord χ) δ) :=
    Summable.of_nonneg_of_le (fun a => by
      have := mass_pos a
      unfold diagonalTerm
      positivity) (majorizes χ δ) ha
  exact ⟨hd, (hd.tsum_le_tsum (majorizes χ δ) ha).trans ht⟩

/-! ## An actual family with growing conductor and height -/

variable [NeZero q]

abbrev Rows (q : ℕ) := {χ : DirichletCharacter ℂ q // χ ≠ 1 ∧ χ.IsPrimitive}

theorem exists_row : Nonempty (Rows 3) := by
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (show (-1 : ZMod 3) ≠ 1 by decide)
  have hn : χ ≠ 1 := fun h => hχ (by rw [h]; exact MulChar.one_apply isUnit_one.neg)
  have hp : χ.IsPrimitive := by
    rw [isPrimitive_def]
    exact ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ χ.conductor_dvd_level).resolve_left
      (mt eq_one_iff_conductor_eq_one.mpr hn)
  exact ⟨⟨χ,hn,hp⟩⟩

def regular (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 then poleFreeLFunction χ s else (s-1) * poleFreeLFunction χ s

def family (q : ℕ) [NeZero q] : Family (Rows q) where
  q := scale
  u i := coord i.val
  v := coord (1 : DirichletCharacter ℂ q)
  f i := LFunction i.val
  g i j := regular (i.val * j.val⁻¹)

lemma regular_differentiable (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regular χ) := by
  change Differentiable ℂ (fun s => regular χ s)
  by_cases h : χ = 1
  · simpa only [regular, ite_eq_left h] using differentiable_poleFreeLFunction χ
  simp only [regular,ite_eq_right h]
  exact (differentiable_id.sub_const _).mul (differentiable_poleFreeLFunction _)

lemma regular_residue (χ : DirichletCharacter ℂ q) : ‖regular χ 1‖ ≤ 1 := by
  by_cases h : χ = 1
  · subst χ
    simp only [regular,ite_true,poleFreeLFunction,LFunctionTrivChar₁,
      Function.update_self,norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hn : 0 ≤ 1 - (p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
    rw [← ofReal_natCast p,← ofReal_inv,← ofReal_one,← ofReal_sub,norm_real,
      Real.norm_eq_abs,abs_of_nonneg hn]
    exact sub_le_self _ (by positivity)
  simp [regular,h]

lemma regular_quot (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    regular χ s / (s-1) = LFunction χ s := by
  have hx : s ≠ 1 := by intro he; simp [he] at hs
  by_cases h : χ = 1
  · subst χ
    simp only [regular,ite_true,poleFreeLFunction,LFunctionTrivChar₁,Function.update_of_ne hx]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)
  rw [regular,ite_eq_right h,poleFreeLFunction,ite_eq_right h,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)]

variable {T δ R t : ℝ} {M : ℕ}

lemma growth (χ : DirichletCharacter ℂ q) (w : ℂ)
    (ht : 1 ≤ T) (hq : (q:ℝ) ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hc : 147/δ ≤ T ^ δ) (hm : 2 ≤ M) (hw : δ ≤ w.re) (hw' : w.re ≤ 4)
    (hb : |t| ≤ 2*T) :
    ‖poleFreeLFunction χ w‖ ≤ T ^ ((3:ℝ)+δ) * (1+|w.im-t|)^M := by
  have hT : 0 < T := by linarith
  have ha : 1 ≤ 3*T/δ := (le_div_iff₀ hd).mpr (by linarith)
  have ha' : 2 * (q:ℝ) + 1 ≤ (3*T/δ) * w.re := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
    rw [div_mul_cancel₀ _ hd.ne']
    linarith
  have hw1 : ‖w‖ + 1 ≤ 7*T*(1+|w.im-t|) := by
    have hn := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_nonneg (hd.le.trans hw)] at hn
    have hb' : |w.im| ≤ |w.im-t| + |t| := by simpa using abs_add_le (w.im-t) t
    linarith [le_mul_of_one_le_left (abs_nonneg (w.im-t)) ht,abs_nonneg (w.im-t)]
  refine (norm_poleFreeLFunction_le_of_re χ (hd.trans_le hw) ha ha').trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw1 2) (by positivity)).trans ?_
  rw [Real.rpow_add hT,Real.rpow_ofNat]
  calc
    _ = T ^ 3 * (147/δ) * (1+|w.im-t|)^2 := by ring
    _ ≤ _ := by gcongr; simp

theorem valid (ht : 1 ≤ T) (hq : (q:ℝ) ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hc : 147/δ ≤ T ^ δ) (hm : 2 ≤ M) (hu : ∑' a, major δ a ≤ T^δ) :
    (family q).Valid T 3 6 δ T M := by
  refine ⟨fun _ => uniform_small _ hd hu, uniform_small _ hd hu, fun i =>
    differentiable_LFunction i.property.1, fun _ _ => regular_differentiable _, ?_, ?_, ?_,
    fun _ => (regular_residue _).trans (Real.one_le_rpow ht hd.le), ?_, ?_⟩
  · intro i s hs
    simpa only [family, inv_one, mul_one] using has_pair i.val (1 : DirichletCharacter ℂ q) s hs
  · intro i j s hs
    simp only [family,regular_quot _ hs]
    exact has_pair _ _ _ hs
  · intro i j hn
    have h : i.val * j.val⁻¹ ≠ 1 := mt mul_inv_eq_one.mp (fun h => hn (Subtype.ext h))
    simp [family,regular,h]
  · intro i w t hw hw' hb
    have hh := growth i.val w ht hq hd hd' hc hm (hd'.trans hw) hw'
      (show |t| ≤ 2*T by linarith)
    rwa [poleFreeLFunction,ite_eq_right i.property.1,show (3:ℝ) = 6/2 by norm_num] at hh
  · intro i j w t hw hw' hb
    let χ := i.val * j.val⁻¹
    have hh := growth χ w ht hq hd hd' hc hm hw hw' hb
    change ‖regular χ w‖ ≤ _
    rw [mul_assoc]
    by_cases h : χ = 1
    · rw [regular,ite_eq_left h]
      exact hh.trans (le_mul_of_one_le_left (by positivity) (by simp))
    rw [regular,ite_eq_right h,norm_mul]
    exact mul_le_mul (by simp) hh (by positivity) (by positivity)

/-! ## Normalization and conjugation for the two parts -/

variable {χ : DirichletCharacter ℂ q} {s : ℂ}

theorem analytic (h : χ ≠ 1) :
    Differentiable ℂ (normalizedCompletion χ) := by
  have hp : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  exact ((differentiable_id.div_const _).const_cpow (.inl hp)).mul
    (differentiable_completedLFunction h)

lemma conj_nat_pow (q : ℕ) (s : ℂ) : conj ((q : ℂ) ^ conj s) = (q : ℂ) ^ s := by
  have ha : (q : ℂ).arg ≠ Real.pi := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  simpa only [map_natCast] using (Complex.conj_cpow (q : ℂ) s ha).symm

theorem conj_right (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    LFunction χ⁻¹ s = conj (LFunction χ (conj s)) := by
  rw [LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ (show 1 < (conj s).re from hs)]
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, conj_nat_pow,
    ← MulChar.star_eq_inv, MulChar.star_apply]
  rfl

theorem reflection (h : χ ≠ 1) (s : ℂ) :
    normalizedCompletion χ⁻¹ s = conj (normalizedCompletion χ (conj s)) := by
  let g : ℂ → ℂ := fun z => conj (normalizedCompletion χ (conj z))
  have hd : Differentiable ℂ g := by
    intro z
    simpa only [Function.comp_def, starRingEnd_self_apply, g] using
      (analytic h (conj z)).conj_conj
  have hI : χ⁻¹ ≠ 1 := inv_ne_one.mpr h
  have heq : normalizedCompletion χ⁻¹ =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with z hz
    have hz' : 1 < z.re := hz
    have h0 : 0 < z.re := by linarith
    dsimp only [g]
    rw [normalizedCompletion_eq _ h0,
      normalizedCompletion_eq _ (show 0 < (conj z).re from h0),
      archFactor, archFactor, gammaFactor_inv, gammaFactor_conj, conj_right _ _ hz',
      show conj z / 2 = conj (z / 2) by rw [map_div₀, map_ofNat], map_mul, map_mul, conj_nat_pow]
    simp
  have hl : AnalyticOnNhd ℂ (normalizedCompletion χ⁻¹) Set.univ := fun z _ => (analytic hI).analyticAt z
  have hr : AnalyticOnNhd ℂ g Set.univ := fun z _ => hd.analyticAt z
  exact hl.eqOn_of_preconnected_of_eventuallyEq hr isPreconnected_univ (Set.mem_univ _) heq (Set.mem_univ s)

def U (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ → ℂ := weightKernel χ s 1 1
def H (χ : DirichletCharacter ℂ q) (s w : ℂ) : ℂ :=
  testKernel s 1 w * normalizedCompletion χ (s+w) / archFactor χ s

def phase (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  conj χ.rootNumber * archFactor χ s / conj (archFactor χ s)

theorem phase_norm (hp : χ.IsPrimitive) (hs : s.re = 1/2) :
    ‖phase χ s‖ = 1 := by
  have ha := archFactor_ne_zero χ (by linarith : 0 < s.re)
  rw [phase,norm_div,norm_mul,norm_conj,norm_conj,norm_rootNumber χ hp,
    one_mul,div_self (norm_ne_zero_iff.mpr ha)]

lemma test_symm (hs : s.re = 1/2) (w : ℂ) :
    conj (testKernel s 1 (-conj w)) = testKernel s 1 w := by
  have hs' : conj s = 1-s := by apply Complex.ext <;> simp [hs]; ring
  rw [testKernel_neg]
  simp only [testKernel,map_mul,map_pow,map_sub,map_one,map_div₀,← Complex.exp_conj,
    starRingEnd_self_apply,hs',sub_sub_cancel,pow_one]
  ring

theorem analytic_H (h : χ ≠ 1) (s : ℂ) : Differentiable ℂ (H χ s) :=
  ((differentiable_testKernel s 1).mul
    ((analytic h).comp ((differentiable_const s).add differentiable_id))).div_const _

theorem first (χ : DirichletCharacter ℂ q) (s w : ℂ) (hw : 0 < (s+w).re) :
    H χ s w = U χ s w * LFunction χ (s+w) := by
  rw [H,U,weightKernel,normalizedCompletion_eq χ hw,ofReal_one,one_cpow,mul_one,pow_one]
  ring

theorem second (h : χ ≠ 1) (hp : χ.IsPrimitive) (hs : s.re = 1/2) (w : ℂ) :
    conj (H χ s (-conj w)) = phase χ s * H χ s w := by
  have hs' : conj s = 1-s := by apply Complex.ext <;> simp [hs]; ring
  have hr : conj (1-(s + -conj w)) = s+w := by
    simp only [map_sub,map_one,map_add,map_neg,starRingEnd_self_apply,hs']
    ring
  have ha := archFactor_ne_zero χ (by linarith : 0 < s.re)
  rw [H,map_div₀,map_mul,test_symm hs,normalizedCompletion_fe hp,reflection h,hr,
    map_mul,starRingEnd_self_apply,H,phase]
  field_simp

theorem middle (h : χ ≠ 1) (hp : χ.IsPrimitive) (hs : s.re = 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, -1 ≤ w.re → w.re ≤ 1 →
      ‖H χ s w‖ ≤ C / (1+|w.im|)^2 := by
  obtain ⟨C,hC,hb⟩ := completedKernel_decay hp (by linarith : 0 < s.re) (by linarith) 1
  let g := fun w => completedKernel χ s 1 w / archFactor χ s
  have hd : Differentiable ℂ g := (differentiable_completedKernel χ s 1).div_const _
  have he : H χ s =ᶠ[𝓝 (0:ℂ)] g := by
    have h0 : s ≠ 0 := by intro hs'; simp [hs'] at hs
    have h1 : s ≠ 1 := by intro hs'; norm_num [hs'] at hs
    have ht := (continuous_const.add continuous_id : Continuous (fun w : ℂ => s+w)).continuousAt
      (x := (0:ℂ))
    filter_upwards [ht.eventually (eventually_ne_nhds (by simpa using h0)),
      ht.eventually (eventually_ne_nhds (by simpa using h1))] with w hw hw'
    dsimp only [g,H]
    rw [completedKernel_eq χ 1 h0 h1 hw hw',pow_one]
  have hl : AnalyticOnNhd ℂ (H χ s) Set.univ := fun z _ => (analytic_H h s).analyticAt z
  have hr : AnalyticOnNhd ℂ g Set.univ := fun z _ => hd.analyticAt z
  refine ⟨C / ‖archFactor χ s‖,by positivity, fun w hw hw' => ?_⟩
  rw [hl.eqOn_of_preconnected_of_eventuallyEq hr isPreconnected_univ
    (Set.mem_univ _) he (Set.mem_univ w)]
  unfold g
  rw [norm_div,div_right_comm C]
  exact div_le_div_of_nonneg_right (hb w hw hw') (norm_nonneg _)

/-! ## Uniform control of the weights -/

omit [NeZero q] in
lemma length_upper {γ : ℝ} (ht : 2 ≤ T) (hq : (q:ℝ) ≤ T) (hg : |γ| ≤ T)
    (h : s.im = γ+t) : analyticLength q s 1 ≤ T ^ (3:ℝ) * (1+|t|) := by
  have hT : 1 ≤ T := by linarith
  have hr : 1 ≤ T ^ (3:ℝ) * (1+|t|) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hT (by norm_num)) (by simp)
  have hi : 1+|s.im| ≤ T^2*(1+|t|) := by
    rw [h]
    have h2 : 1+T ≤ T^2 := by nlinarith
    linarith [abs_add_le γ t,le_mul_of_one_le_left (abs_nonneg t)
      (one_le_pow₀ (n := 2) hT)]
  have hl : (q:ℝ)*(1+|s.im|) ≤ T ^ (3:ℝ) * (1+|t|) := by
    rw [Real.rpow_ofNat,pow_succ',mul_assoc]
    exact mul_le_mul hq hi (by positivity) (by linarith)
  unfold analyticLength
  exact (Real.rpow_le_rpow (by positivity) hl (by norm_num : (0:ℝ) ≤ (↑(1:ℕ):ℝ)/2)).trans
    ((Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (↑(1:ℕ):ℝ)/2 ≤ 1)).trans
      (Real.rpow_one _).le)

theorem weights (hd : 0 < δ) (R : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (T : ℝ), 2 ≤ T → D ≤ T ^ δ →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ T →
      ∀ (s : ℂ) (γ t : ℝ) (M : ℕ), s.re = 1/2 → s.im = γ+t → |γ| ≤ T → R ≤ M →
      TestBound (U χ s) T 6 δ R t M := by
  obtain ⟨D,hD,hb⟩ := weightKernel_bound (δ := 1/2) (a := δ) (b := R)
    (by norm_num) le_rfl (by linarith) 1
  refine ⟨D,hD,?_⟩
  intro T ht hdt q hq0 χ hq s γ t M hs hi hg hM
  have hT : 0 < T := by linarith
  constructor
  · intro w hw
    exact (differentiableAt_weightKernel χ s 1 (by norm_num : (0:ℝ) < 1)
      (show 0 < (s+w).re by rw [add_re]; linarith [hw.1])).differentiableWithinAt
  intro w hw hw'
  have hh := hb χ s w 1 hs.ge (by linarith) one_pos hw hw'
  rw [div_one] at hh
  refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hu := length_upper ht hq hg hi
  have h0 := hd.le.trans hw
  have hl := Real.rpow_le_rpow (analyticLength_pos (NeZero.pos _) _ _).le hu h0
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hT.le] at hl
  have hv := Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1+|t|) (hw'.trans hM)
  rw [Real.rpow_natCast] at hv
  refine (mul_le_mul hdt hl (Real.rpow_nonneg (analyticLength_pos (NeZero.pos _) _ _).le _) (by positivity)).trans ?_
  rw [show (6:ℝ)/2=3 by norm_num,Real.rpow_add hT,mul_left_comm (T ^ δ)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)

theorem dual_bound (hp : χ.IsPrimitive) (hs : s.re = 1/2)
    (hu : TestBound (U χ s) T 6 δ R t M) :
    TestBound (fun w => phase χ s * U χ s w) T 6 δ R t M := by
  refine ⟨hu.1.const_mul _, fun w hw hw' => ?_⟩
  rw [norm_mul,phase_norm hp hs,one_mul]
  exact hu.2 w hw hw'

lemma on_right (i : Rows q) (hv : (family q).Valid T 3 6 δ T M)
    (hd : δ ≤ 1/8) (hs : s.re = 1/2) (w : ℂ) (hw : 1 ≤ w.re) :
    ‖LFunction i.val (s+w)‖ ≤ 2 * T ^ δ := by
  have ha := hv.target i (s+w) (by rw [add_re];linarith)
  obtain ⟨h1,h2⟩ := (hv.rows i).pair hv.column
    (show 1+δ ≤ (s+w).re by rw [add_re];linarith)
  change ‖(family q).f i (s+w)‖ ≤ _
  rw [← ha.tsum_eq]
  exact (norm_tsum_le_tsum_norm h1).trans h2

theorem reflect_row (i : Rows q) (hv : (family q).Valid T 3 6 δ T M)
    (hd0 : 0 < δ) (hd : δ ≤ 1/8) (ht : 2 ≤ T) (hs : s.re = 1/2)
    (hu : TestBound (U i.val s) T 6 δ R t M) :
    FunctionalEquation (LFunction i.val) s T 6 δ R t M := by
  have h := i.property.1
  have hp := i.property.2
  have ha := archFactor_ne_zero i.val (by linarith : 0 < s.re)
  refine ⟨H i.val s,U i.val s,fun w => phase i.val s * U i.val s w,?_,
    (analytic_H h s).differentiableOn,?_,hu,dual_bound hp hs hu,?_⟩
  · rw [H,add_zero,testKernel_zero,one_mul,normalizedCompletion_eq _ (by linarith : 0 < s.re)]
    exact mul_div_cancel_left₀ _ ha
  · obtain ⟨C,hC,hb⟩ := middle h hp hs
    let B := T ^ (6/2*R+δ) * (1+|t|)^M * (2*T^δ)
    have hT : 1 ≤ T := by linarith
    have hB : 0 ≤ B := by unfold B; positivity
    have hright (z : ℂ) (hz : 1 ≤ z.re) (hz' : z.re ≤ R) :
        ‖H i.val s z‖ ≤ B / (1+|z.im|)^2 := by
      rw [first _ _ _ (by rw [add_re]; linarith),norm_mul]
      have hh := hu.2 z (by linarith) hz'
      refine (mul_le_mul hh (on_right i hv hd hs z hz) (norm_nonneg _) (by positivity)).trans ?_
      unfold B
      rw [div_mul_eq_mul_div]
      gcongr
    refine ⟨max C B,by positivity,fun w hw hw' => ?_⟩
    rcases le_total 1 w.re with hr|hr
    · exact (hright w hr hw').trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    rcases le_total (-1) w.re with hl|hl
    · exact (hb w hl hr).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hl' := hright (-conj w) (by simp;linarith) (by simp;linarith)
    have he := congrArg norm (second h hp hs w)
    rw [norm_conj,norm_mul,phase_norm hp hs,one_mul] at he
    rw [he,neg_im,conj_im,neg_neg] at hl'
    exact hl'.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro w hw _
    have hh := first i.val s w (by rw [add_re];linarith)
    refine ⟨hh,?_⟩
    simp only [Complex.star_def,second h hp hs,hh,mul_assoc]

/-- At each scale take any modulus up to T, the whole set of primitive
nonprincipal characters at that modulus and the entire height range T.
The exponents are chosen for a simple verification of the hypotheses. -/
theorem realized {δ R : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/8) :
    ∃ M : ℕ, ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ T →
      (family q).Valid T 3 6 δ T M ∧ (family q).Reflects T 6 δ R T M := by
  obtain ⟨D,_,hb⟩ := weights hδ R
  obtain ⟨m,hm⟩ := exists_nat_ge R
  let M := m+2
  have hm' : R ≤ (M:ℝ) := hm.trans (by unfold M;push_cast;linarith)
  refine ⟨M,?_⟩
  have ht := tendsto_rpow_atTop hδ
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually (eventually_ge_atTop D),
    ht.eventually (eventually_ge_atTop (147/δ)),
    ht.eventually (eventually_ge_atTop (∑' a, major δ a))] with T hT hD hc hu
  intro q h0 hq
  have hv := valid (by linarith : 1 ≤ T) hq hδ hd hc (by omega : 2 ≤ M) hu
  refine ⟨hv,?_⟩
  intro i γ t hg
  let z := (1/2 : ℂ) + ((γ+t : ℝ):ℂ)*I
  have hs : z.re = 1/2 := by simp [z]
  have hi : z.im = γ+t := by simp [z]
  exact reflect_row i hv hδ hd hT hs (hb T hT hD q i.val hq z γ t M hs hi hg hm')

/-- End-to-end check of the quantifiers, including the choice of the strip
before the growth exponent. The zero count uses actual analytic orders.
The ramified Gram factors of higher rank and gamma parameters with negative
real shifts are treated in the paper, outside this example. -/
theorem density_test (σ₀ ε : ℝ) (hσ₀ : 1 / 2 < σ₀) (hε : 0 < ε) :
    Nonempty (Rows 3) ∧ ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ T →
      ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 1 → ∀ Z : Finset (Rows q × ℂ),
        (∀ z ∈ Z, |z.2.im| ≤ T ∧ σ ≤ z.2.re ∧ z.2.re ≤ 1) →
        (∑ z ∈ Z, (analyticOrderNatAt ((family q).f z.1) z.2 : ℝ)) ≤
          T ^ ((2 * 3 / (2 * σ - 1) + 6) * (1 - σ) + ε) := by
  refine ⟨exists_row, ?_⟩
  obtain ⟨δ, R, hδ, hd, _, hbound⟩ :=
    cuspidalDensity 6 σ₀ (min ε (1/8)) (by norm_num) hσ₀ (by positivity)
  obtain ⟨M, hfamily⟩ := realized (R := R) hδ (hd.trans (min_le_right _ _))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbound M, hfamily] with T hT h hv
  intro q hq₀ hq σ hs hs' Z hZ
  obtain ⟨hval, href⟩ := hv q hq
  refine (h _ (family q) 3 6 T (by norm_num) (by norm_num) (by norm_num) le_rfl hT
    hval href σ hs hs' Z hZ).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hT (add_le_add_right (min_le_left _ _) _)

end CharacterTest
