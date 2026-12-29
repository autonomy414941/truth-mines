module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Twist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A nonvacuous ordinary SU(2) Wilson torus test

On the 2 × 2 × 2 spatial torus there are six matchings of four links
each. The temporal-link integrals can be estimated by averaging over
these matchings. A second Haar moment then suffices to bound the
one-layer to two-layer partition function ratio. This is a fixed-cutoff,
strong-coupling check of the thermal test.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open MeasureTheory Finset Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

namespace WilsonScreening.SmallBox

variable {β : ℝ}

private theorem int_c {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem half_second :
    (∫ g, halfTrace g ^ 2 ∂sunHaar 2) = 1/4 := by
  have h := integral_spinCharacter_mul 1 1
  simp only [spinCharacter_one, ite_true] at h
  simp only [halfTrace, div_pow, integral_div]
  rw [show (fun g : SUN 2 => g.1.trace.re ^ 2) =
      (fun g : SUN 2 => g.1.trace.re * g.1.trace.re) by funext; rw [sq], h]
  ring

theorem half_zero : (∫ g, halfTrace g ∂sunHaar 2) = 0 := by
  have h := integral_spinCharacter_mul 1 0
  norm_num [spinCharacter_one] at h
  rw [show halfTrace = fun g : SUN 2 => g.1.trace.re / 2 from rfl, integral_div, h, zero_div]

theorem half_bound (g : SUN 2) : |halfTrace g| ≤ 1 := by
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  rw [halfTrace, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num at h
  linarith

private theorem scalar (x : ℝ) (hx : |x| ≤ 1) (hb : 0 ≤ β) (ht : β ≤ 1/40) :
    Real.cosh (6*β*x) ≤ 1 + 9/791*x^2 := by
  let y := (6*β*x)^2 / 2
  have h1 : y ≤ 9/800*x^2 := by
    unfold y
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb ht 2) (sq_nonneg x)]
  have h2 : y ≤ 9/800 := by
    have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hs
    linarith
  apply (Real.cosh_le_exp_half_sq _).trans
  change Real.exp y ≤ _
  have hd : (1-y)*Real.exp y ≤ 1 := by
    have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hu
    linarith only [hu]
  apply le_of_mul_le_mul_left _ (show 0 < 1-y by linarith)
  linarith only [hd, h1, mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]

theorem one_edge (hb : 0 ≤ β) (ht : β ≤ 1/40) :
    (∫ g, Real.exp (6*β*halfTrace g) ∂sunHaar 2) ≤ 3173/3164 := by
  let f := fun g => Real.exp (6*β*halfTrace g)
  have hf : Continuous f := Real.continuous_exp.comp (continuous_const.mul continuous_halfTrace)
  have hneg (g : SUN 2) : halfTrace (signElement true * g) = -halfTrace g := by
    change halfTrace (CenterFlux.flip true g) = _
    simp [halfTrace, neg_div]
  have hi : (∫ g, Real.cosh (6*β*halfTrace g) ∂sunHaar 2) = ∫ g, f g ∂sunHaar 2 := by
    have he (g) : Real.cosh (6*β*halfTrace g) = (f g + f (signElement true * g))/2 := by
      simp only [f, hneg, Real.cosh_eq, mul_neg]
    simp_rw [he]
    rw [integral_div, integral_add (int_c hf) (int_c (by fun_prop)),
      integral_mul_left_eq_self]
    ring
  change (∫ g, f g ∂sunHaar 2) ≤ _
  rw [← hi]
  calc
    _ ≤ ∫ g, (1 + 9/791 * halfTrace g ^ 2) ∂sunHaar 2 := by
      have hu := continuous_halfTrace
      apply integral_mono (int_c (by fun_prop)) (int_c (by fun_prop))
      exact fun g => scalar _ (half_bound g) hb ht
    _ = _ := by
      have hu := continuous_halfTrace
      rw [integral_add (integrable_const _) (int_c (by fun_prop)), integral_const_mul, half_second]
      norm_num

/-! ## Six directed matchings -/

abbrev S : Fin 3 → ℕ := fun _ => 2
instance ne (i : Fin 3) : NeZero (S i) := inferInstanceAs (NeZero 2)

abbrev X := Site4D (sliceLengths S)
abbrev E := SliceLink S
abbrev G := X → SUN 2
abbrev U := SliceSpace S 2
abbrev ν := vertexHaar S 2
abbrev μ := sunProductHaar 2 E
abbrev Color := Fin 3 × ZMod 2

def src (e : E) := e.1.1
def dst (e : E) := shiftSite (src e) e.1.2
def axis (e : E) : Fin 3 := Fin.pred e.1.2 e.2
def bit (x : X) (i : Fin 3) : ZMod 2 := x i.succ
def color (e : E) : Color := (axis e,bit (src e) (axis e))
def row (c : Color) := Finset.univ.filter (fun e : E => color e = c)

theorem axis_eq (e : E) : (axis e).succ = e.1.2 := Fin.succ_pred _ _

theorem dst_bit (e : E) : bit (dst e) (axis e) = bit (src e) (axis e) + 1 := by
  have he : dst e = shiftSite (src e) (axis e).succ := by rw [axis_eq, dst]
  rw [he, bit, shiftSite, Function.update_self]
  rfl

theorem src_dst (e f : E) (h : color e = color f) : src e ≠ dst f := by
  intro hh
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  rw [ha, hh, dst_bit] at hb
  exact one_ne_zero (add_left_cancel (hb.trans (add_zero _).symm))

theorem src_inj (e f : E) (h : color e = color f) (he : src e = src f) : e = f := by
  have ha := (Prod.mk.inj h).1
  exact Subtype.ext (Prod.ext he ((axis_eq e).symm.trans ((congrArg Fin.succ ha).trans (axis_eq f))))

theorem dst_inj (e f : E) (h : color e = color f) (he : dst e = dst f) : e = f := by
  apply src_inj _ _ h
  have ha := (Prod.mk.inj h).1
  have hj := (axis_eq e).symm.trans ((congrArg Fin.succ ha).trans (axis_eq f))
  unfold dst at he
  rw [hj] at he
  funext j
  have hi := congrFun he j
  by_cases hd : j = f.1.2
  · subst j
    simp only [shiftSite, Function.update_self] at hi
    exact add_right_cancel hi
  · simpa only [shiftSite, Function.update_of_ne hd] using hi

theorem x_card : Fintype.card X = 8 := by
  simp only [X,Site4D,Fintype.card_pi,ZMod.card,Fin.prod_univ_four]
  rfl

theorem row_card (c : Color) : (row c).card ≤ 4 := by
  have hr {e f : E} (he : e ∈ row c) (hf : f ∈ row c) : color e = color f :=
    (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
  have hs : (row c |>.image src).card = (row c).card :=
    card_image_of_injOn (fun e he f hf => src_inj _ _ (hr he hf))
  have ht : (row c |>.image dst).card = (row c).card :=
    card_image_of_injOn (fun e he f hf => dst_inj _ _ (hr he hf))
  have hd : Disjoint ((row c).image src) ((row c).image dst) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,hm⟩ := mem_image.mp hy
    exact src_dst e f (hr he hf) hm.symm
  have h := card_le_univ (((row c).image src) ∪ ((row c).image dst))
  rw [card_union_of_disjoint hd, hs, ht, x_card] at h
  omega

/-! ## Haar integration on a matching -/

def spin (A B : U) (e : E) (g : G) : SUN 2 :=
  g (src e) * B e * (g (dst e))⁻¹ * (A e)⁻¹

theorem spin_cont (A B : U) (e : E) : Continuous (spin A B e) := by
  unfold spin
  fun_prop

def update (e : E) (z : SUN 2) : G := fun x => if x = src e then z else 1

theorem update_here (A B : U) (e : E) (z : SUN 2) (g : G) :
    spin A B e (update e z * g) = z * spin A B e g := by
  simp only [spin, Pi.mul_apply, update, ite_true, ite_eq_right (src_dst e e rfl).symm,
    one_mul, mul_assoc]

theorem update_other (A B : U) (e d : E) (hd : d ≠ e) (hc : color d = color e)
    (z : SUN 2) (g : G) : spin A B d (update e z * g) = spin A B d g := by
  have he : src d ≠ src e := fun h => hd (src_inj _ _ hc h)
  simp only [spin, Pi.mul_apply, update, ite_eq_right (src_dst e d hc.symm).symm,
    ite_eq_right he, one_mul]

theorem factor (A B : U) (e : E) {f : SUN 2 → ℝ} {H : G → ℝ} (hf : Continuous f)
    (hh : Continuous H) (hi : ∀ z g, H (update e z * g) = H g) :
    (∫ g, f (spin A B e g) * H g ∂ν) =
      (∫ z, f z ∂sunHaar 2) * ∫ g, H g ∂ν := by
  let F := fun (z : SUN 2) (g : G) => f (z * spin A B e g) * H g
  have hs := spin_cont A B e
  have h (z : SUN 2) :
      (∫ g, F z g ∂ν) = ∫ g, f (spin A B e g) * H g ∂ν := by
    have he := integral_mul_left_eq_self (μ := ν)
      (fun g => f (spin A B e g) * H g) (update e z)
    simpa only [F, update_here, hi] using he
  have hfub : Integrable (Function.uncurry F) ((sunHaar 2).prod ν) := by
    apply int_c
    unfold Function.uncurry F
    fun_prop
  calc
    _ = ∫ z, ∫ g, F z g ∂ν ∂sunHaar 2 := by simp only [h, integral_const, probReal_univ, one_smul]
    _ = ∫ g, ∫ z, F z g ∂sunHaar 2 ∂ν := integral_integral_swap hfub
    _ = _ := by
      unfold F
      simp only [integral_mul_const, integral_mul_right_eq_self, integral_const_mul]

theorem spin_zero (A B : U) (e : E) : (∫ g, halfTrace (spin A B e g) ∂ν) = 0 := by
  have h := factor A B e continuous_halfTrace (H := fun _ => 1) continuous_const (by intros; rfl)
  simpa only [half_zero, zero_mul, mul_one] using h

theorem matching (A B : U) {f : SUN 2 → ℝ} (hf : Continuous f) (s : Finset E)
    (hc : ∀ e ∈ s, ∀ d ∈ s, color e = color d) :
    (∫ g, ∏ e ∈ s, f (spin A B e g) ∂ν) = (∫ z, f z ∂sunHaar 2)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hm (d) (hd : d ∈ s) : color d = color e :=
      hc _ (mem_insert_of_mem hd) _ (mem_insert_self _ _)
    have ho := ih fun i hi j hj => (hm i hi).trans (hm j hj).symm
    simp only [prod_insert he, card_insert_of_notMem he, pow_succ']
    rw [← ho]
    apply factor A B e hf
    · exact continuous_finsetProd _ fun d _ => hf.comp (spin_cont _ _ _)
    · intro z g
      apply prod_congr rfl
      intro d hd
      rw [update_other A B e d (by intro h; subst d; contradiction) (hm d hd)]

/-! ## Temporal-link average for arbitrary boundary fields -/

def phi (β : ℝ) (A B : U) (g : G) :=
  Real.exp (β * ∑ e, halfTrace (spin A B e g))

theorem phi_cont (β : ℝ) (A B : U) : Continuous (phi β A B) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_halfTrace.comp (spin_cont A B e)))

theorem phi_lo (β : ℝ) (A B : U) : 1 ≤ ∫ g, phi β A B g ∂ν := by
  have hc (e : E) : Continuous (fun g => halfTrace (spin A B e g)) :=
    continuous_halfTrace.comp (spin_cont A B e)
  have h0 : Continuous (fun g => β * ∑ e, halfTrace (spin A B e g)) :=
    continuous_const.mul (continuous_finsetSum _ fun e _ => hc e)
  have he :
      (∫ g, (β * ∑ e, halfTrace (spin A B e g)) + 1 ∂ν) = 1 := by
    rw [integral_add (int_c h0)
      (integrable_const _), integral_const_mul, integral_finsetSum _ (fun e _ => int_c (hc e))]
    simp [spin_zero]
  rw [← he]
  exact integral_mono
    (int_c (h0.add continuous_const))
    (int_c (phi_cont β A B)) (fun _ => Real.add_one_le_exp _)

theorem colors_card : Fintype.card Color = 6 := by simp [Color,ZMod.card]

private theorem exp_avg (f : Color → ℝ) :
    6*Real.exp (∑ c, f c) ≤ ∑ c, Real.exp (6*f c) := by
  let a := ∑ c, f c
  have he (c : Color) :
      Real.exp a * (6*f c-a+1) ≤ Real.exp (6*f c) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos a).le).trans
    rw [← Real.exp_add,add_sub_cancel]
  have h := sum_le_sum (s := univ) (fun c _ => he c)
  rw [← Finset.mul_sum, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    sum_const, sum_const, card_univ, colors_card, nsmul_eq_mul, nsmul_eq_mul] at h
  change 6*Real.exp a ≤ _
  dsimp only [a] at *
  push_cast at h
  linarith only [h]

def part (β : ℝ) (A B : U) (c : Color) (g : G) :=
  Real.exp (6*(β * ∑ e ∈ row c, halfTrace (spin A B e g)))

theorem part_cont (β : ℝ) (A B : U) (c : Color) : Continuous (part β A B c) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
    (continuous_finsetSum _ fun e _ => continuous_halfTrace.comp (spin_cont A B e))))

theorem part_upper (hb : 0 ≤ β) (ht : β ≤ 1/40) (A B : U) (c : Color) :
    (∫ g, part β A B c g ∂ν) ≤ (3173/3164)^4 := by
  let f := fun z => Real.exp (6*β*halfTrace z)
  have hf : Continuous f := Real.continuous_exp.comp (continuous_const.mul continuous_halfTrace)
  have hc : ∀ e ∈ row c, ∀ d ∈ row c, color e = color d :=
    fun _ he _ hd => (mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm
  have hp : 0 ≤ ∫ z, f z ∂sunHaar 2 := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have he (g : G) : part β A B c g = ∏ e ∈ row c, f (spin A B e g) := by
    rw [part, ← mul_assoc, Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  rw [matching A B hf (row c) hc]
  exact (pow_le_pow_left₀ hp (one_edge hb ht) _).trans
    (pow_le_pow_right₀ (by norm_num) (row_card c))

theorem phi_hi (hb : 0 ≤ β) (ht : β ≤ 1/40) (A B : U) :
    (∫ g, phi β A B g ∂ν) ≤ (3173/3164)^4 := by
  have hi (g : G) : 6*phi β A B g ≤ ∑ c, part β A B c g := by
    have h := exp_avg fun c => β * ∑ e ∈ row c, halfTrace (spin A B e g)
    have hr : (∑ c : Color, ∑ e ∈ row c, halfTrace (spin A B e g)) =
        ∑ e, halfTrace (spin A B e g) := by
      simp only [row, sum_filter]
      rw [sum_comm]
      simp
    rw [← Finset.mul_sum, hr] at h
    exact h
  have hj := integral_mono (μ := ν) ((int_c (phi_cont β A B)).const_mul 6)
    (int_c (continuous_finsetSum _ fun c _ => part_cont β A B c)) hi
  rw [integral_const_mul, integral_finsetSum _ (fun c _ => int_c (part_cont β A B c))] at hj
  have hk := hj.trans (sum_le_sum (fun c _ => part_upper hb ht A B c))
  rw [sum_const, card_univ, colors_card, nsmul_eq_mul] at hk
  push_cast at hk
  linarith only [hk]

/-! ## Comparison of the diagonal with the ordinary square -/

def mass (β : ℝ) (A : U) :=
  Real.exp (-(β * Fintype.card E + spatialActionOnSlice β (sliceLift A)))

def base (β : ℝ) (A B : U) :=
  Real.exp (-(β * Fintype.card E + spatialActionOnSlice β (sliceLift A) / 2 +
      spatialActionOnSlice β (sliceLift B) / 2))

theorem mass_cont (β : ℝ) : Continuous (mass β) :=
  Real.continuous_exp.comp (continuous_const.add
    ((continuous_spatialActionOnSlice β).comp continuous_sliceLift)).neg

theorem mass_pos (β : ℝ) (A : U) : 0 < mass β A := Real.exp_pos _

theorem base_sq (β : ℝ) (A B : U) : base β A B ^ 2 = mass β A * mass β B := by
  rw [base, sq, mass, mass, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem slab (β : ℝ) (A B : U) (g : G) :
    slabWilsonWeight β A B g = base β A B * phi β A B g := by
  have he : temporalEnergyWithLinks A B g =
      (Fintype.card E : ℝ) - ∑ e, halfTrace (spin A B e g) := by
    rw [temporalEnergyWithLinks, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one, Nat.cast_ofNat]
    rfl
  rw [slabWilsonWeight, he, base, phi, ← Real.exp_add]
  congr 1
  ring

theorem diagonal (hb : 0 ≤ β) (ht : β ≤ 1/40) (A : U) :
    (∫ g, slabWilsonWeight β A A g ∂ν) ≤ (3173 / 3164)^4 * mass β A := by
  have hh : base β A A = mass β A := by
    rw [base, mass]
    congr 1
    ring
  simp only [slab, integral_const_mul, hh]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (phi_hi hb ht A A) (mass_pos β A).le

theorem off_diagonal (β : ℝ) (A B : U) :
    mass β A * mass β B ≤ (∫ g, slabWilsonWeight β A B g ∂ν)^2 := by
  rw [← base_sq]
  simp only [slab, integral_const_mul]
  have hp : 0 ≤ base β A B := (Real.exp_pos _).le
  exact pow_le_pow_left₀ hp (le_mul_of_one_le_right hp (phi_lo β A B)) 2

theorem small_box_ratio (hb : 0 ≤ β) (ht : β ≤ 1/40) (K : C(U × U, ℝ))
    (hk : ∀ A B, K (A,B) = ∫ g, slabWilsonWeight β A B g ∂ν) :
    (∫ x, K (x,x) ∂μ)^2 ≤ (1 + 47/2000) * ∫ z, K z ^ 2 ∂μ.prod μ := by
  let b := mass β
  have hc : Continuous b := mass_cont β
  have hm : Integrable b μ := int_c hc
  have h1 : (∫ x, K (x,x) ∂μ) ≤ (3173/3164)^4 * ∫ x, b x ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (int_c (by fun_prop)) (hm.const_mul _) ?_
    intro x
    exact (hk x x).le.trans (diagonal hb ht x)
  have h0 : 0 ≤ ∫ x, K (x,x) ∂μ := by
    apply integral_nonneg
    intro x
    change 0 ≤ K (x,x)
    rw [hk]
    exact integral_nonneg (fun _ => (slabWilsonWeight_pos _ _ _ _).le)
  have h2 : (∫ x, b x ∂μ)^2 ≤ ∫ z, K z^2 ∂μ.prod μ := by
    have he : (∫ z : U × U, b z.1*b z.2 ∂μ.prod μ) = (∫ x, b x ∂μ)^2 := by
      rw [integral_prod _ (int_c (by fun_prop))]
      simp only [integral_const_mul, integral_mul_const, sq]
    rw [← he]
    apply integral_mono (int_c (by fun_prop)) (int_c (by fun_prop))
    rintro ⟨x,y⟩
    change b x * b y ≤ K (x,y)^2
    rw [hk]
    exact off_diagonal β _ _
  refine (pow_le_pow_left₀ h0 h1 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul (by norm_num) h2 (sq_nonneg _) (by norm_num)

end WilsonScreening.SmallBox
