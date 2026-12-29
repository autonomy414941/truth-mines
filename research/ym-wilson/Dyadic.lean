module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteKernelTrace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.QuadraticDiscriminant
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Sheets
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
import Mathlib.MeasureTheory.Integral.Pi
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StringTension
public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.ElectricRectangles
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A four-dimensional finite-size test on dyadic periodic tori

The input is one ordinary (untwisted) pressure defect. We track errors
both on nearly cubic tori and on a sequence with *two* long transverse
directions. The latter is designed to turn exponential errors in length
into exponential errors in the area of the short face.

For the trace and pressure method see Daugherty, Ward and Ryan, Zenodo 25452048.
For the three-dimensional use of long directions in the area recursion
see Sussman and Alpöge, YM3 II, Section 19, and Rémondière, Zenodo 25628350.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open TruthMines.Core.MeasureTheory.GaugeTheory
open Finset Filter Topology

namespace WilsonScreening.Dyadic

/-! ## Ordinary partition functions -/

abbrev Array4 := ℕ → ℕ → ℕ → ℕ → ℝ

/-- The last two inequalities are homogeneous in the single-step spectrum.
There is no infinite-volume pressure or leading eigenvalue in the data. -/
structure Law (P : Array4) : Prop where
  pos : ∀ a b c d, 0 < P a b c d
  swap01 : ∀ a b c d, P a b c d = P b a c d
  swap12 : ∀ a b c d, P a b c d = P a c b d
  swap23 : ∀ a b c d, P a b c d = P a b d c
  second : ∀ a b c d, P (a+1) b c d ≤ P a b c d ^ 2
  fourth : ∀ a b c d, 2 * (P (a+1) b c d ^ 2 - P (a+2) b c d) ≤
    (P a b c d ^ 2 - P (a+1) b c d) ^ 2

private theorem trace_fin {ι : Type} (f : ι → ℝ) (hf : ∀ j, 0 ≤ f j) (s : Finset ι) :
    2 * ((∑ j ∈ s, f j ^ 2)^2 - ∑ j ∈ s, f j ^ 4) ≤
      ((∑ j ∈ s, f j)^2 - ∑ j ∈ s, f j ^ 2)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    simp only [sum_insert h]
    have hd : 0 ≤ (∑ j ∈ s, f j)^2 - ∑ j ∈ s, f j ^ 2 :=
      sub_nonneg.mpr (sum_sq_le_sq_sum_of_nonneg (fun j _ => hf j))
    have hs : 0 ≤ ∑ j ∈ s, f j := sum_nonneg (fun j _ => hf j)
    linarith only [ih, mul_nonneg (mul_nonneg (hf i) hs) hd, mul_nonneg (sq_nonneg (f i)) hd]

theorem trace_124 {ι : Type} (f : ι → ℝ) (hf : ∀ j, 0 ≤ f j) {s t u : ℝ}
    (hs : HasSum f s) (ht : HasSum (fun i => f i ^ 2) t)
    (hu : HasSum (fun i => f i ^ 4) u) :
    t ≤ s^2 ∧ 2 * (t^2 - u) ≤ (s^2 - t)^2 := by
  change Tendsto (fun a : Finset ι => ∑ i ∈ a, f i) atTop (𝓝 s) at hs
  change Tendsto (fun a : Finset ι => ∑ i ∈ a, f i ^ 2) atTop (𝓝 t) at ht
  change Tendsto (fun a : Finset ι => ∑ i ∈ a, f i ^ 4) atTop (𝓝 u) at hu
  exact ⟨le_of_tendsto_of_tendsto ht (hs.pow 2)
      (Eventually.of_forall fun a => sum_sq_le_sq_sum_of_nonneg (fun j _ => hf j)),
    le_of_tendsto_of_tendsto (((ht.pow 2).sub hu).const_mul 2) (((hs.pow 2).sub ht).pow 2)
      (Eventually.of_forall (trace_fin f hf))⟩

def side (n a : ℕ) := n * 2 ^ a

instance side_ne (n a : ℕ) [NeZero n] : NeZero (side n a) := by
  unfold side
  infer_instance

theorem side_succ (n a : ℕ) : side n (a+1) = side n a * 2 := by
  rw [side, side, pow_succ, mul_assoc]

def space (n b c d : ℕ) : Fin 3 → ℕ := ![side n b, side n c, side n d]

def box (n a b c d : ℕ) : Fin 4 → ℕ := Fin.cons (side n a) (space n b c d)

instance space_ne (n b c d : ℕ) [NeZero n] (j : Fin 3) : NeZero (space n b c d j) := by
  fin_cases j
  · exact side_ne n b
  · exact side_ne n c
  · exact side_ne n d

instance box_ne (n a b c d : ℕ) [NeZero n] (j : Fin 4) : NeZero (box n a b c d j) := by
  exact Fin.cases (side_ne n a) (space_ne n b c d) j

def ordinary (N n : ℕ) [NeZero n] (β : ℝ) : Array4 :=
  fun a b c d => partitionFunction N (box n a b c d) β

theorem box01 (n a b c d : ℕ) : box n a b c d = box n b a c d ∘ Equiv.swap 0 1 := by
  funext j
  fin_cases j <;> rfl

theorem box12 (n a b c d : ℕ) : box n a b c d = box n a c b d ∘ Equiv.swap 1 2 := by
  funext j
  fin_cases j <;> rfl

theorem box23 (n a b c d : ℕ) : box n a b c d = box n a b d c ∘ Equiv.swap 2 3 := by
  funext j
  fin_cases j <;> rfl

theorem ordinary_law (N n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    Law (ordinary N n β) := by
  have ht (a b c d : ℕ) :
      ordinary N n β (a+1) b c d ≤ ordinary N n β a b c d ^ 2 ∧
      2 * (ordinary N n β (a+1) b c d ^ 2 - ordinary N n β (a+2) b c d) ≤
        (ordinary N n β a b c d ^ 2 - ordinary N n β (a+1) b c d) ^ 2 := by
    obtain ⟨ι, _, f, h, _, hs⟩ :=
      exists_hilbertBasis_eigenvalues_spatialPhysicalWilsonTransfer N (space n b c d) hβ
    refine trace_124 (fun i => f i ^ side n a) (fun i => pow_nonneg (h i) _)
      (hs (side n a)) ?_ ?_
    · have hpow : (fun i => (f i ^ side n a)^2) = fun i => f i ^ side n (a+1) := by
        funext i
        rw [side_succ, pow_mul]
      rw [hpow]
      exact hs _
    · have hpow : (fun i => (f i ^ side n a)^4) = fun i => f i ^ side n (a+2) := by
        funext i
        rw [side_succ, side_succ, mul_assoc, pow_mul, show (2:ℕ)*2 = 4 by rfl]
      rw [hpow]
      exact hs _
  exact ⟨fun _ _ _ _ => partitionFunction_pos _ _ _,
    fun a b c d => (WilsonTransfer.partitionFunction_congr (box01 n a b c d) β).trans
      (partitionFunction_comp_perm N _ _ β),
    fun a b c d => (WilsonTransfer.partitionFunction_congr (box12 n a b c d) β).trans
      (partitionFunction_comp_perm N _ _ β),
    fun a b c d => (WilsonTransfer.partitionFunction_congr (box23 n a b c d) β).trans
      (partitionFunction_comp_perm N _ _ β),
    fun a b c d => (ht a b c d).1, fun a b c d => (ht a b c d).2⟩

/-! ## Defect estimates -/

variable {P : Array4}

def D (P : Array4) : Array4 :=
  fun a b c d => P a b c d ^ 2 / P (a+1) b c d - 1

theorem one_D (P : Array4) (a b c d : ℕ) :
    1 + D P a b c d = P a b c d ^ 2 / P (a+1) b c d := by
  rw [D, add_sub_cancel]

theorem D_le_iff (h : Law P) (a b c d : ℕ) (x : ℝ) :
    D P a b c d ≤ x ↔ P a b c d ^ 2 ≤ (1+x) * P (a+1) b c d := by
  rw [← div_le_iff₀ (h.pos (a+1) b c d), ← one_D, add_le_add_iff_left]

theorem D_nonneg (h : Law P) (a b c d : ℕ) : 0 ≤ D P a b c d := by
  rw [D, sub_nonneg, le_div_iff₀ (h.pos _ _ _ _), one_mul]
  exact h.second _ _ _ _

theorem D12 (h : Law P) (a b c d : ℕ) : D P a b c d = D P a c b d := by
  rw [D, D, h.swap12 a b c d, h.swap12 (a+1) b c d]

theorem D23 (h : Law P) (a b c d : ℕ) : D P a b c d = D P a b d c := by
  rw [D, D, h.swap23 a b c d, h.swap23 (a+1) b c d]

/-- Cost of increasing a transverse extent. The third factor is a defect
in the direction being enlarged, on the box with the first side doubled. -/
theorem lateral (h : Law P) (a b c d : ℕ) :
    1 + D P a (b+1) c d ≤ (1 + D P a b c d)^2 * (1 + D P b (a+1) c d) := by
  rw [one_D, one_D, one_D, h.swap01 b (a+1), h.swap01 (b+1) (a+1)]
  have hi : P a (b+1) c d ≤ P a b c d ^ 2 := by
    rw [h.swap01 a (b+1), h.swap01 a b]
    exact h.second b a c d
  calc
    _ ≤ (P a b c d ^ 2)^2 / P (a+1) (b+1) c d :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (h.pos _ _ _ _).le hi 2)
        (h.pos _ _ _ _).le
    _ = _ := by
      have hn := h.pos (a+1) b c d
      have hm := h.pos (a+1) (b+1) c d
      field_simp

/-- The second elementary symmetric polynomial of the squared weights
is bounded by the square of the second elementary symmetric polynomial.
Here we use a rational majorant on a short interval. -/
theorem axial (h : Law P) {a b c d : ℕ} {x : ℝ}
    (hx : D P a b c d ≤ x) (ht : x ≤ 3/16) :
    D P (a+1) b c d ≤ 51/100 * x^2 := by
  have hn := (D_nonneg h _ _ _ _).trans hx
  have hs := (D_le_iff h _ _ _ _ _).mp hx
  have ho := h.second a b c d
  have he := h.fourth a b c d
  have hv := h.pos (a+1) b c d
  have hu := h.pos (a+2) b c d
  have hi : 2 * (P (a+1) b c d ^ 2 - P (a+2) b c d) ≤
      x^2 * P (a+1) b c d ^ 2 := by
    refine he.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ho) (by linarith only [hs]) _
  have hq : (1 + 51/100 * x^2) * (2 - x^2) ≥ 2 := by
    have h2 := pow_le_pow_left₀ hn ht 2
    have h3 : 0 ≤ 2/100 - 51/100*x^2 := by linarith
    linarith only [mul_nonneg (sq_nonneg x) h3]
  rw [D_le_iff h]
  linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 + (51:ℝ)/100 * x^2 by positivity),
    mul_le_mul_of_nonneg_right hq (sq_nonneg (P (a+1) b c d))]

theorem edge_step (h : Law P) {a b c : ℕ} {x : ℝ}
    (hx : D P a (a+1) b c ≤ x) (ht : x ≤ 1/10) :
    D P a (a+2) b c ≤ 11/5 * x := by
  have hn := (D_nonneg h _ _ _ _).trans hx
  have hh := axial h hx (by linarith)
  have h1 : (1 + x)^2 ≤ 1 + 21/10 * x := by linarith only [mul_le_mul_of_nonneg_left ht hn]
  have h2 : (1 + x)^2 ≤ 121/100 := by linarith only [h1, ht]
  apply le_of_add_le_add_left (a := (1:ℝ))
  refine (lateral h a (a+1) b c).trans ?_
  have hp := D_nonneg h a (a+1) b c
  calc
    _ ≤ (1+x)^2 * (1 + 51/100*x^2) := by
      have := D_nonneg h (a+1) (a+1) b c
      gcongr
    _ ≤ _ := by
      linarith only [h1, mul_le_mul_of_nonneg_right h2 (sq_nonneg x),
        mul_le_mul_of_nonneg_left ht hn, hn]

/-! ## A single datum and propagation through three lateral doublings -/

def Close (P : Array4) (a : ℕ) (x : ℝ) : Prop :=
  ∀ b c d, 1 ≤ b → b ≤ a+1 → 1 ≤ c → c ≤ a+1 → 1 ≤ d → d ≤ a+1 →
    D P a b c d ≤ x

variable {a : ℕ} {x : ℝ}

theorem Close.nonneg (h : Law P) (hx : Close P a x) : 0 ≤ x :=
  (D_nonneg h _ _ _ _).trans (hx 1 1 1 le_rfl (by omega) le_rfl (by omega) le_rfl (by omega))

theorem extend (h : Law P) {b c d : ℕ} (ht : x ≤ 1/10)
    (hi : ∀ i, 1 ≤ i → i ≤ a+1 → D P a i c d ≤ x) (hb : 1 ≤ b) (hb' : b ≤ a+2) :
    D P a b c d ≤ 11/5*x := by
  by_cases he : b = a+2
  · subst b
    exact edge_step h (hi _ (by omega) le_rfl) ht
  · have hs := hi b hb (by omega)
    linarith only [hs, D_nonneg h a b c d]

theorem Close.one (h : Law P) (hx : Close P a x) (ht : x ≤ 1/10)
    {b c d : ℕ} (hb : 1 ≤ b) (hb' : b ≤ a+2)
    (hc : 1 ≤ c) (hc' : c ≤ a+1) (hd : 1 ≤ d) (hd' : d ≤ a+1) :
    D P a b c d ≤ 11/5*x :=
  extend h ht (fun i hi hi' => hx i c d hi hi' hc hc' hd hd') hb hb'

theorem Close.two (h : Law P) (hx : Close P a x) (ht : x ≤ 1/64)
    {b c d : ℕ} (hb : 1 ≤ b) (hb' : b ≤ a+2)
    (hc : 1 ≤ c) (hc' : c ≤ a+2) (hd : 1 ≤ d) (hd' : d ≤ a+1) :
    D P a b c d ≤ 11/5*(11/5*x) := by
  apply extend h (by linarith) _ hb hb'
  intro i hi hi'
  rw [D12 h]
  exact hx.one h (by linarith) hc hc' hi hi' hd hd'

theorem Close.three (h : Law P) (hx : Close P a x) (ht : x ≤ 1/64)
    {b c d : ℕ} (hb : 1 ≤ b) (hb' : b ≤ a+2)
    (hc : 1 ≤ c) (hc' : c ≤ a+2) (hd : 1 ≤ d) (hd' : d ≤ a+2) :
    D P a b c d ≤ 11/5*(11/5*(11/5*x)) := by
  apply extend h (by linarith) _ hb hb'
  intro i hi hi'
  rw [D12 h, D23 h]
  exact hx.two h ht hc hc' hd hd' hi hi'

theorem Close.succ (h : Law P) (hx : Close P a x) (ht : x ≤ 1/64) :
    Close P (a+1) (64*x^2) := by
  intro b c d hb hb' hc hc' hd hd'
  have h1 := hx.three h ht hb hb' hc hc' hd hd'
  refine (axial h h1 (by linarith)).trans ?_
  linarith only [sq_nonneg x]

/-- A conservative rational threshold. -/
def small (P : Array4) : Prop := D P 0 1 1 1 ≤ 1/65536

def err (a : ℕ) : ℝ := (1/64)*(1/1024)^(2^a : ℕ)

theorem err_pos (a : ℕ) : 0 < err a := by unfold err; positivity

theorem err_le (a : ℕ) : err a ≤ 1/64 :=
  mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem err_succ (a : ℕ) : err (a+1) = 64*(err a)^2 := by
  unfold err
  rw [pow_succ, pow_mul]
  ring

theorem err_anti : Antitone err := by
  apply antitone_nat_of_succ_le
  intro a
  rw [err_succ]
  linarith only [mul_le_mul_of_nonneg_right (err_le a) (err_pos a).le]

theorem propagate (h : Law P) (hs : small P) (a : ℕ) : Close P a (err a) := by
  induction a with
  | zero =>
    intro b c d hb hb' hc hc' hd hd'
    obtain rfl : b = 1 := by omega
    obtain rfl : c = 1 := by omega
    obtain rfl : d = 1 := by omega
    have he : err 0 = 1/65536 := by norm_num [err]
    rw [he]
    exact hs
  | succ a ih =>
    rw [err_succ]
    exact ih.succ h (err_le a)

/-! ## Two transverse sides as large as the short-face area -/

theorem lateral_linear (h : Law P) {b c d : ℕ} (ha : D P a b c d ≤ x)
    (hb : D P b (a+1) c d ≤ x) (ht : x ≤ 1/4) :
    D P a (b+1) c d ≤ 4*x := by
  have hn := D_nonneg h a b c d
  have hm := D_nonneg h b (a+1) c d
  have hx := hn.trans ha
  have hi : (1+x)^2 * (1+x) ≤ 1 + 4*x := by
    linarith only [mul_le_mul_of_nonneg_left ht hx, mul_le_mul_of_nonneg_left ht (sq_nonneg x), hx]
  have hj : 1+D P a (b+1) c d ≤ 1 + 4*x :=
    (lateral h a b c d).trans (le_trans (by gcongr) hi)
  linarith only [hj]

theorem grow_pair (h : Law P) (hs : small P) {b c : ℕ}
    (hb : 1 ≤ b) (hb' : b ≤ a+1) (hc : a+1 ≤ c)
    (hp : D P a b c c ≤ x) (hm : err a ≤ x) (ht : x ≤ 1/64) :
    D P a b (c+1) (c+1) ≤ 16*x := by
  have h0 := propagate h hs c
  have hx : err c ≤ x := (err_anti (show a ≤ c by omega)).trans hm
  have h1 : D P a b (c+1) c ≤ 4*x := by
    rw [D12 h]
    apply lateral_linear h
    · rw [D12 h]
      exact hp
    · exact (h0 (a+1) b c (by omega) (by omega) hb (by omega) (by omega) (by omega)).trans hx
    · linarith
  have h2 : D P a b (c+1) (c+1) ≤ 4*(4*x) := by
    rw [D12 h]
    apply lateral_linear h
    · rw [D12 h, D23 h]
      exact h1
    · exact (h0 (a+1) b (c+1) (by omega) (by omega) hb (by omega) (by omega) le_rfl).trans
        (by linarith only [hx, err_pos c])
    · linarith
  linarith only [h2]

theorem loss_le (a k : ℕ) (hk : k ≤ a) : (16:ℝ)^k * err a ≤ 1/64 := by
  have ha : k ≤ 2^a := hk.trans (Nat.lt_two_pow_self (n := a)).le
  have hi : (16:ℝ)^k ≤ 1024^(2^a : ℕ) :=
    (pow_le_pow_left₀ (by norm_num) (show (16:ℝ) ≤ 1024 by norm_num) k).trans
      (pow_le_pow_right₀ (by norm_num) ha)
  unfold err
  rw [one_div (1024:ℝ), inv_pow, mul_left_comm, ← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr hi)

theorem elongated (h : Law P) (hs : small P) {b k : ℕ} (hb : 1 ≤ b)
    (hb' : b ≤ a+1) (hk : k ≤ a) :
    D P a b (a+1+k) (a+1+k) ≤ 16^k * err a := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact propagate h hs a _ _ _ hb hb' (by omega) le_rfl (by omega) le_rfl
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    apply grow_pair h hs hb hb' (by omega) (ih (by omega)) _ (loss_le _ _ (by omega))
    exact le_mul_of_one_le_left (err_pos a).le (one_le_pow₀ (by norm_num))

theorem elongated_le (h : Law P) (hs : small P) {b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hb' : b ≤ a+1) : D P a b (2*a) (2*a) ≤ 1/64 := by
  have he : 2*a = a+1+(a-1) := by omega
  rw [he]
  exact (elongated h hs hb hb' (Nat.sub_le a 1)).trans (loss_le _ _ (Nat.sub_le a 1))

/-! ## Flux from sector and twisted partition inequalities -/

/-- Here T is one real order-two twisted partition function. The powers in
the last inequality correspond to log convexity at lengths s, 2s and 4s. -/
structure Sectors (P T : Array4) : Prop where
  pos : ∀ a b c d, 0 < T a b c d
  le : ∀ a b c d, T a b c d ≤ P a b c d
  swap01 : ∀ a b c d, T a b c d = T b a c d
  swap23 : ∀ a b c d, T a b c d = T a b d c
  odd : ∀ a b c d, 2*(P (a+1) b c d - T (a+1) b c d) ≤
    (P a b c d - T a b c d)^2
  even : ∀ a b c d, 2*(P (a+1) b c d + T (a+1) b c d) ≤
    (P a b c d + T a b c d)^2
  trans : ∀ a b c d, T a b (c+1) d ^ 3 ≤ T a b c d ^ 2 * T a b (c+2) d

def probability (P T : Array4) : Array4 :=
  fun a b c d => (1 - T a b c d / P a b c d)/2

/-- The recursion below also applies to any probability satisfying these
bounds directly, with no assumption on the number of center sectors. -/
structure Control (P p : Array4) : Prop where
  nonneg : ∀ a b c d, 0 ≤ p a b c d
  le : ∀ a b c d, p a b c d ≤ D P a b c d
  swap01 : ∀ a b c d, p a b c d = p b a c d
  swap23 : ∀ a b c d, p a b c d = p a b d c
  short : ∀ a b c d, p (a+1) b c d ≤ (1 + D P a b c d) * p a b c d ^ 2
  long : ∀ a b c d, p a b (c+2) d ≤ 3 * p a b (c+1) d + D P c a b d

private theorem sector_majorant {r s u v : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hs : 0 < s) (hsr : s ≤ r)
    (ho : 2*(u-v) ≤ (r-s)^2) (he : 2*(u+v) ≤ (r+s)^2) :
    (1-s/r)/2 ≤ r^2/u - 1 := by
  have hi : 2*u ≤ (r+s)*r := by linarith only [ho, he, mul_le_mul_of_nonneg_right hsr hs.le]
  have hn : u ≤ r^2 := by linarith only [hi, mul_le_mul_of_nonneg_right hsr hr.le]
  have hj := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hsr)
  have hk := mul_le_mul_of_nonneg_right hi hr.le
  field_simp
  linarith only [hj, hk]

private theorem sector_square {r s u v : ℝ} (hr : 0 < r) (hu : 0 < u)
    (ho : 2*(u-v) ≤ (r-s)^2) :
    (1-v/u)/2 ≤ (r^2/u)*((1-s/r)/2)^2 := by
  field_simp
  linarith only [ho]

private theorem long_ratio {r s t u v w : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hsr : s ≤ r^2) (hts : t ≤ s^2)
    (hur : u ≤ r) (hvs : v ≤ s) (h3 : v^3 ≤ u^2*w) :
    (1-w/t)/2 ≤ 3*((1-v/s)/2) + (r^2/s-1) := by
  have hi : (v/s)^3 ≤ (r^2/s)*(w/t) := by
    have h4 := h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hur 2) hw.le)
    have h5 := mul_le_mul h4 hts ht.le (by positivity)
    field_simp
    linarith only [h5]
  have hl : 0 ≤ r^2/s - 1 := sub_nonneg.mpr ((one_le_div hs).mpr hsr)
  have hq : 0 < v/s := div_pos hv hs
  have hh : v/s ≤ 1 := (div_le_one hs).mpr hvs
  have hb : 3*(v/s)-2 ≤ (v/s)^3 := by
    linarith only [mul_nonneg (sq_nonneg (v/s-1)) (show 0 ≤ v/s+2 by linarith)]
  by_cases he : 1 ≤ w/t
  · linarith only [he, hh, hl]
  · have hd : (r^2/s-1)*(w/t) ≤ r^2/s-1 := mul_le_of_le_one_right hl (le_of_not_ge he)
    linarith only [hd, hi, hb, hl]

theorem Sectors.control {T : Array4} (h : Law P) (g : Sectors P T) :
    Control P (probability P T) where
  nonneg a b c d := div_nonneg
    (sub_nonneg.mpr ((div_le_one (h.pos _ _ _ _)).mpr (g.le a b c d))) (by norm_num)
  le a b c d := sector_majorant (h.pos _ _ _ _) (h.pos _ _ _ _) (g.pos _ _ _ _)
    (g.le a b c d) (g.odd a b c d) (g.even a b c d)
  swap01 a b c d := by rw [probability, probability, h.swap01, g.swap01]
  swap23 a b c d := by rw [probability, probability, h.swap23, g.swap23]
  short a b c d := by
    rw [one_D]
    exact sector_square (h.pos _ _ _ _) (h.pos _ _ _ _) (g.odd a b c d)
  long a b c d := by
    have he (i : ℕ) : P i a b d = P a b i d := by
      rw [h.swap01 i a, h.swap12 a i b]
    have hb (i : ℕ) : P a b (i+1) d ≤ P a b i d ^ 2 := by
      rw [← he, ← he]
      exact h.second _ _ _ _
    rw [D, he c, he (c+1)]
    exact long_ratio (h.pos _ _ _ _) (h.pos _ _ _ _) (h.pos _ _ _ _)
      (g.pos _ _ _ _) (g.pos _ _ _ _) (g.pos _ _ _ _) (hb _) (hb _)
      (g.le _ _ _ _) (g.le _ _ _ _) (g.trans a b c d)

/-! ## The short-face area recursion -/

variable {p : Array4}

def tube (p : Array4) (k : ℕ) : ℝ := p (k+1) (k+1) (2*k+2) (2*k+2)

theorem short_pair (h : Law P) (hs : small P) (g : Control P p) (ha : 1 ≤ a) :
    p (a+1) (a+1) (2*a) (2*a) ≤ 8 * p a a (2*a) (2*a) ^ 4 := by
  have h1 : p (a+1) a (2*a) (2*a) ≤ 2 * p a a (2*a) (2*a)^2 :=
    (g.short _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (by linarith only [elongated_le h hs ha ha (Nat.le_succ a)]) (sq_nonneg _))
  have h2 : p (a+1) (a+1) (2*a) (2*a) ≤ 2 * p a (a+1) (2*a) (2*a)^2 :=
    (g.short _ _ _ _).trans (mul_le_mul_of_nonneg_right
      (by linarith only [elongated_le h hs ha (by omega : 1 ≤ a+1) le_rfl]) (sq_nonneg _))
  rw [g.swap01 a (a+1)] at h2
  linarith only [h2, pow_le_pow_left₀ (g.nonneg _ _ _ _) h1 2]

theorem long_pair (h : Law P) (hs : small P) (g : Control P p) {b c : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ c+1) (hb : 1 ≤ b) (hb' : b ≤ c+1) :
    p a b (c+2) (c+2) ≤ 9 * p a b (c+1) (c+1) + 6 * err c := by
  have hp := propagate h hs c
  have h1 := g.long a b c (c+1)
  have h2 := g.long a b c (c+2)
  rw [g.swap23 a b (c+1) (c+2)] at h2
  have hi := hp a b (c+1) ha ha' hb hb' (by omega) le_rfl
  have hj : D P c a b (c+2) ≤ 11/5*err c := by
    rw [D23 h, D12 h]
    exact hp.one h (by linarith only [err_le c]) (by omega) le_rfl ha ha' hb hb'
  linarith only [hi, hj, h1, h2, err_pos c]

theorem area_step (h : Law P) (hs : small P) (g : Control P p) (k : ℕ) :
    tube p (k+1) ≤ 648 * tube p k ^ 4 + 60 * err (2*k+1) := by
  have h1 := short_pair h hs g (show 1 ≤ k+1 by omega)
  rw [show 2*(k+1) = 2*k+2 by omega] at h1
  have h2 := long_pair (a := k+2) (b := k+2) (c := 2*k+1)
    h hs g (by omega) (by omega) (by omega) (by omega)
  have h3 := long_pair (a := k+2) (b := k+2) (c := 2*k+2)
    h hs g (by omega) (by omega) (by omega) (by omega)
  unfold tube
  rw [show 2*(k+1)+2 = 2*k+2+2 by omega]
  linarith only [h1, h2, h3, err_anti (Nat.le_succ (2*k+1))]

def target (k : ℕ) : ℝ := (1/16)*(1/8)^(4^k : ℕ)

theorem target_step (k : ℕ) :
    648 * target k ^ 4 + 60 * err (2*k+1) ≤ target (k+1) := by
  have hp : (0:ℝ) < (1/8)^(4^k : ℕ) := by positivity
  have he : err (2*k+1) ≤ (1/64)*(1/256)*((1/8)^(4^k : ℕ))^4 := by
    have hi : (1/256:ℝ)^(4^k : ℕ) ≤ 1/256 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
    unfold err
    rw [pow_succ, pow_mul (2:ℕ) 2 k, show (2:ℕ)^2 = 4 by rfl, mul_comm (4^k) 2,
      pow_mul, show ((1:ℝ)/1024)^2 = (1/256)*(1/8)^4 by norm_num,
      mul_pow, ← pow_mul, mul_comm 4 (4^k), pow_mul]
    linarith only [mul_le_mul_of_nonneg_right hi (pow_nonneg hp.le 4)]
  rw [target, target, pow_succ (4:ℕ) k, pow_mul]
  linarith only [he, pow_nonneg hp.le 4]

/-- A one-box test for decay exponential in the *area*, not just in a
side, with exponentially growing ratios of transverse to short sides. -/
theorem area (h : Law P) (hs : small P) (g : Control P p) (k : ℕ) :
    tube p k ≤ (1/16)*(1/8)^(4^k : ℕ) := by
  change tube p k ≤ target k
  induction k with
  | zero =>
    have hb : tube p 0 ≤ err 1 :=
      (g.le 1 1 2 2).trans (propagate h hs 1 1 2 2 le_rfl (by omega) (by omega) le_rfl
        (by omega) le_rfl)
    exact hb.trans (by norm_num [target, err])
  | succ k ih =>
    refine (area_step h hs g k).trans (le_trans ?_ (target_step k))
    have hn : 0 ≤ tube p k := g.nonneg _ _ _ _
    gcongr

theorem area_ordinary (N n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (hs : small (ordinary N n β)) (g : Control (ordinary N n β) p) (k : ℕ) :
    tube p k ≤ (1/16)*(1/8)^(4^k : ℕ) :=
  area (ordinary_law N n hβ) hs g k

end WilsonScreening.Dyadic

end
end

/-!
# Real cyclic kernels with a possible closing involution

For a symmetric real kernel K on a compact probability space and an
invariant involution J, inserting J on one closing edge gives the
difference of the two sector traces. On even cycles the sector traces
are nonnegative and submultiplicative under doubling. Ordinary positive
even traces are log convex. No positivity assumption is needed on the
integral operator.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open MeasureTheory Finset Filter
open TruthMines.Core.MeasureTheory.GaugeTheory

namespace WilsonScreening.Cycles

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem integrable_c {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (μ : Measure X) [IsProbabilityMeasure μ]

variable [T2Space X]

omit [SecondCountableTopology X] [T2Space X] in
theorem parameter {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] {F : Y → X → ℝ} (hF : Continuous F.uncurry) :
    Continuous (fun y => ∫ x, F y x ∂μ) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hF isCompact_univ)

abbrev Kernel (X : Type*) [TopologicalSpace X] := C(X × X, ℝ)

def join (K H : Kernel X) : Kernel X :=
  ⟨fun z => ∫ u, K (z.1,u)*H (u,z.2) ∂μ,
    parameter μ (by unfold Function.uncurry; fun_prop)⟩

theorem join_apply (K H : Kernel X) (x y : X) :
    join μ K H (x,y) = ∫ u, K (x,u)*H (u,y) ∂μ := rfl

theorem join_assoc (K H L : Kernel X) :
    join μ (join μ K H) L = join μ K (join μ H L) := by
  ext ⟨x,y⟩
  simp only [join_apply, ← integral_mul_const, ← integral_const_mul, mul_assoc]
  exact integral_integral_swap (integrable_c (by unfold Function.uncurry; fun_prop))

/-- For convenience the zeroth kernel here is the zero kernel. Only
strictly positive lengths are used. -/
def steps (K : Kernel X) : ℕ → Kernel X
  | 0 => 0
  | 1 => K
  | n+2 => join μ K (steps K (n+1))

theorem steps_one (K : Kernel X) : steps μ K 1 = K := by rw [steps]

theorem steps_succ (K : Kernel X) {n : ℕ} (hn : 0 < n) :
    steps μ K (n+1) = join μ K (steps μ K n) := by
  cases n with
  | zero => omega
  | succ n => rw [steps]

theorem steps_add (K : Kernel X) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    steps μ K (m+n) = join μ (steps μ K m) (steps μ K n) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hd : m = 0
    · subst m
      rw [steps_one, add_comm, steps_succ μ K hn]
    · rw [show m+1+n = m+n+1 by omega, steps_succ μ K (show 0 < m+n by omega),
        steps_succ μ K (show 0 < m by omega), ih (by omega), join_assoc]

def Symmetric (K : Kernel X) : Prop := ∀ x y, K (x,y) = K (y,x)

theorem sym_steps {K : Kernel X} (h : Symmetric K) (n : ℕ) : Symmetric (steps μ K n) := by
  induction n with
  | zero =>
    intro x y
    simp [steps]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rwa [steps_one]
    intro x y
    have hp : 0 < n := by omega
    calc
      _ = join μ K (steps μ K n) (x,y) := by rw [steps_succ μ K hp]
      _ = join μ (steps μ K n) K (y,x) := by
        rw [join_apply, join_apply]
        apply integral_congr_ae
        filter_upwards with u
        rw [h x u, ih u y, mul_comm]
      _ = _ := by rw [steps_add μ K hp (by decide : 0 < 1), steps_one]

omit [SecondCountableTopology X] [T2Space X] in
theorem integral_cs {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ)*(∫ x, g x^2 ∂μ) := by
  have h (t : ℝ) : 0 ≤ (∫ x, f x^2 ∂μ) * (t*t) +
      (2 * ∫ x, f x*g x ∂μ) * t + ∫ x, g x^2 ∂μ := by
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (integrable_c (by fun_prop)) (integrable_c (by fun_prop)),
      ← integral_add (integrable_c (by fun_prop)) (integrable_c (by fun_prop))]
    apply integral_nonneg
    intro x
    change 0 ≤ f x ^ 2 * (t*t) + (2*(f x*g x))*t + g x^2
    linarith only [sq_nonneg (t*f x + g x)]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

def tr (K : Kernel X) (n : ℕ) : ℝ := ∫ x, steps μ K n (x,x) ∂μ

theorem tr_add {K : Kernel X} (h : Symmetric K) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    tr μ K (m+n) = ∫ z : X × X, steps μ K m z * steps μ K n z ∂μ.prod μ := by
  rw [tr, steps_add μ K hm hn, integral_prod _ (integrable_c (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  rw [join_apply]
  apply integral_congr_ae
  filter_upwards with y
  rw [sym_steps μ h n y x]

theorem tr_double {K : Kernel X} (h : Symmetric K) {n : ℕ} (hn : 0 < n) :
    tr μ K (2*n) = ∫ z : X × X, (steps μ K n z)^2 ∂μ.prod μ := by
  simp only [two_mul, tr_add μ h hn hn, sq]

theorem tr_nonneg {K : Kernel X} (h : Symmetric K) {n : ℕ} (hn : 0 < n) :
    0 ≤ tr μ K (2*n) := by
  rw [tr_double μ h hn]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem tr_cs {K : Kernel X} (h : Symmetric K) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    tr μ K (m+n)^2 ≤ tr μ K (2*m) * tr μ K (2*n) := by
  rw [tr_add μ h hm hn, tr_double μ h hm, tr_double μ h hn]
  exact integral_cs _ (steps μ K m).continuous (steps μ K n).continuous

/-- Cubic inequality with exponents at m, 2m, 4m. -/
theorem tr_logconvex {K : Kernel X} (h : Symmetric K) {m : ℕ} (hm : 0 < m)
    (he : Even m) : tr μ K (2*m)^3 ≤ tr μ K m ^ 2 * tr μ K (2*(2*m)) := by
  obtain ⟨n,rfl⟩ := he
  have hn : 0 < n := by omega
  have h1 := tr_cs μ h hn (show 0 < 3*n by omega)
  have h2 := tr_cs μ h hm (show 0 < 2*(n+n) by omega)
  rw [show n+3*n = 2*(n+n) by omega, show 2*n=n+n by omega,
    show 2*(3*n)=n+n+2*(n+n) by omega] at h1
  have h0 := tr_nonneg μ h hm
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  rcases h0.eq_or_lt with hq|hq
  · rw [← hq, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (tr_nonneg μ h (by omega))
  · apply le_of_mul_le_mul_left _ hq
    linarith only [h4]

theorem tr_square {K : Kernel X} (h : Symmetric K) {m : ℕ} (hm : 0 < m)
    (he : Even m) : tr μ K (2*m) ≤ (tr μ K m)^2 := by
  obtain ⟨n,rfl⟩ := he
  have hn : 0 < n := by omega
  let f := steps μ K n
  let s : X → ℝ := fun x => ∫ y, f (x,y)^2 ∂μ
  have hc : Continuous s := parameter μ (by unfold Function.uncurry; fun_prop)
  have hs : tr μ K (n+n) = ∫ x, s x ∂μ := by
    rw [← two_mul, tr_double μ h hn, integral_prod _ (integrable_c (by fun_prop))]
  have hsq (x y : X) : steps μ K (n+n) (x,y)^2 ≤ s x*s y := by
    rw [steps_add μ K hn hn, join_apply]
    have heq (t : X) : steps μ K n (t,y) = f (y,t) := sym_steps μ h _ _ _
    simp_rw [heq]
    exact integral_cs μ (f := fun t => f (x,t)) (g := fun t => f (y,t))
      (by fun_prop) (by fun_prop)
  rw [tr_double μ h hm, hs, sq, ← integral_mul_const]
  calc
    _ ≤ ∫ z : X × X, s z.1*s z.2 ∂μ.prod μ :=
      integral_mono (integrable_c (by fun_prop)) (integrable_c (by fun_prop)) (fun z => hsq z.1 z.2)
    _ = _ := by
      rw [integral_prod _ (integrable_c (by fun_prop))]
      simp only [integral_const_mul]

/-! ## An involution acting at an endpoint -/

structure Flip where
  map : X → X
  cont : Continuous map
  inv : Function.Involutive map
  change : ∀ f : X → ℝ, (∫ x, f (map x) ∂μ) = ∫ x, f x ∂μ

variable {μ} (J : Flip μ)

def Moves (K : Kernel X) : Prop := ∀ x y, K (J.map x,y) = K (x,J.map y)

theorem change_join {K H : Kernel X} (h : Moves J H) (x y : X) :
    (∫ u, K (x,J.map u)*H (u,y) ∂μ) = join μ K H (x,J.map y) := by
  rw [← J.change (fun u => K (x,J.map u)*H (u,y)), join_apply]
  simp only [J.inv _, h _ _]

theorem moves_join {K H : Kernel X} (h : Moves J K) (h' : Moves J H) :
    Moves J (join μ K H) := by
  intro x y
  rw [join_apply, ← change_join J h']
  simp only [h _ _]

theorem moves_steps {K : Kernel X} (h : Moves J K) (m : ℕ) :
    Moves J (steps μ K m) := by
  induction m with
  | zero => intro x y; simp [steps]
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      rwa [steps_one]
    rw [steps_succ μ K (by omega : 0 < m)]
    exact moves_join J h ih

def sector (s : ℝ) (K : Kernel X) : Kernel X :=
  ⟨fun z => (K z + s*K (z.1,J.map z.2))/2,
    by have hJ := J.cont; fun_prop⟩

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ]
  [T2Space X] in
theorem sector_apply (s : ℝ) (K : Kernel X) (x y : X) :
    sector J s K (x,y) = (K (x,y)+s*K (x,J.map y))/2 := rfl

omit [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ]
  [T2Space X] in
theorem sym_sector {K : Kernel X} (h : Symmetric K) (hJ : Moves J K) (s : ℝ) :
    Symmetric (sector J s K) := by
  intro x y
  rw [sector_apply, sector_apply, h x y, h x (J.map y), hJ]

theorem sector_join {K H : Kernel X} {s : ℝ} (hs : s^2 = 1) (h : Moves J H) :
    join μ (sector J s K) (sector J s H) = sector J s (join μ K H) := by
  have hJ := J.cont
  ext ⟨x,y⟩
  have h0 := change_join (K := K) J h x y
  have h1 := change_join (K := K) J h x (J.map y)
  rw [J.inv y] at h1
  have h2 : (∫ u, ((K (x,u)*H (u,y) + s*(K (x,u)*H (u,J.map y))) +
      (s*(K (x,J.map u)*H (u,y)) + K (x,J.map u)*H (u,J.map y)))/4 ∂μ) =
      sector J s (join μ K H) (x,y) := by
    rw [integral_div, integral_add (integrable_c (by fun_prop)) (integrable_c (by fun_prop)),
      integral_add (integrable_c (by fun_prop)) (integrable_c (by fun_prop)),
      integral_add (integrable_c (by fun_prop)) (integrable_c (by fun_prop)),
      integral_const_mul, integral_const_mul, h0, h1, sector_apply, join_apply, join_apply]
    ring
  rw [join_apply, ← h2]
  apply integral_congr_ae
  filter_upwards with u
  rw [sector_apply, sector_apply]
  linarith only [congrArg (fun r => r*K (x,J.map u)*H (u,J.map y)) hs]

theorem sector_steps {K : Kernel X} {s : ℝ} (hs : s^2 = 1) (h : Moves J K)
    {m : ℕ} (hm : 0 < m) :
    steps μ (sector J s K) m = sector J s (steps μ K m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : m = 0
    · subst m
      rw [steps_one, steps_one]
    have hi : 0 < m := by omega
    rw [steps_succ μ _ hi, steps_succ μ _ hi, ih hi, sector_join J hs (moves_steps J h m)]

def marked (K : Kernel X) (n : ℕ) : ℝ := ∫ x, steps μ K n (x,J.map x) ∂μ

theorem tr_sector {K : Kernel X} {s : ℝ} (hs : s^2 = 1) (h : Moves J K) {m : ℕ} (hm : 0 < m) :
    tr μ (sector J s K) m = (tr μ K m + s*marked J K m)/2 := by
  have hJ := J.cont
  simp only [tr, sector_steps J hs h hm, sector_apply, integral_div, marked]
  rw [integral_add (integrable_c (by fun_prop)) (integrable_c (by fun_prop)), integral_const_mul]

theorem marked_le {K : Kernel X} (h : Symmetric K) (hJ : Moves J K) {m : ℕ}
    (hm : 0 < m) (he : Even m) : marked J K m ≤ tr μ K m := by
  obtain ⟨n, rfl⟩ := he
  have hp := tr_nonneg μ (sym_sector J h hJ (-1)) (show 0 < n by omega)
  rw [two_mul, tr_sector J (by norm_num : (-1:ℝ)^2 = 1) hJ hm] at hp
  linarith only [hp]

theorem marked_square {K : Kernel X} (h : Symmetric K) (hJ : Moves J K) {m : ℕ}
    (hm : 0 < m) (he : Even m) {s : ℝ} (hs : s^2 = 1) :
    2*(tr μ K (2*m)+s*marked J K (2*m)) ≤ (tr μ K m+s*marked J K m)^2 := by
  have hp := tr_square μ (sym_sector J h hJ s) hm he
  rw [tr_sector J hs hJ (by omega : 0 < 2*m), tr_sector J hs hJ hm] at hp
  linarith only [hp]

/-! ## The original integral on a periodic lattice -/

variable (μ)

omit [T2Space X] in
private theorem split_integral {n : ℕ} {F : (Fin (n + 1) → X) → ℝ}
    (hF : Continuous F) :
    (∫ z, F z ∂(Measure.pi fun _ : Fin (n + 1) => μ)) =
      ∫ u, ∫ x, F (Fin.cons u x) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  let ν : Measure (Fin n → X) := Measure.pi fun _ : Fin n => μ
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
  have he : MeasurePreserving e (μ.prod ν) (Measure.pi fun _ : Fin (n + 1) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have eq (z : X × (Fin n → X)) : e z = Fin.cons z.1 z.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
  have hI : Integrable (fun z => F (e z)) (μ.prod ν) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr (integrable_c hF)
  rw [← he.integral_comp' F, integral_prod _ hI]
  simp only [eq, ν]

private def path (K : Kernel X) {n : ℕ} (z : Fin (n+1) → X) (u : X) :=
  (∏ i : Fin n, K (z i.castSucc, z i.succ)) * K (z (Fin.last n),u)

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] in
private theorem path_cons (K : Kernel X) {n : ℕ} (z : Fin (n+1) → X) (u x : X) :
    path K (Fin.cons x z : Fin (n+2) → X) u = K (x,z 0)*path K z u := by
  unfold path
  rw [Fin.prod_univ_succ, mul_assoc]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc,
    ← Fin.succ_last]

private theorem integral_path (K : Kernel X) (n : ℕ) (x u : X) :
    (∫ z : Fin n → X, path K (Fin.cons x z : Fin (n+1) → X) u
        ∂(Measure.pi fun _ => μ)) = steps μ K (n+1) (x,u) := by
  induction n generalizing x with
  | zero =>
    simp [steps, path, Fin.last_zero]
  | succ n ih =>
    have hc : Continuous (fun z : Fin (n+1) → X =>
        path K (Fin.cons x z : Fin (n+2) → X) u) := by
      simp_rw [path_cons]
      unfold path
      fun_prop
    rw [split_integral μ hc, steps_succ μ K (Nat.succ_pos n), join_apply]
    apply integral_congr_ae
    filter_upwards with v
    simp only [path_cons, Fin.cons_zero, integral_const_mul, ih]

def cycle (K : Kernel X) (F : X → X) (n : ℕ) [NeZero n] : ℝ :=
  ∫ z : ZMod n → X, ∏ i : ZMod n,
    K (z i, if i = -1 then F (z (i+1)) else z (i+1)) ∂(Measure.pi fun _ => μ)

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [T2Space X] in
private theorem order_integral (n : ℕ) (K : ZMod (n+1) → X × X → ℝ) :
    (∫ z : ZMod (n+1) → X, ∏ i : ZMod (n+1), K i (z i,z (i+1))
      ∂(Measure.pi fun _ => μ)) =
    ∫ z : Fin (n+1) → X,
      (∏ i : Fin n, K (ZMod.finEquiv (n+1) i.castSucc) (z i.castSucc,z i.succ)) *
        K (ZMod.finEquiv (n+1) (Fin.last n)) (z (Fin.last n),z 0)
      ∂(Measure.pi fun _ => μ) := by
  have h := FiniteKernelTrace.integral_zmod_closedPath_family μ n
    (fun t z => (K t z : ℂ))
  simp only [← Complex.ofReal_prod, ← Complex.ofReal_mul, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem cycle_eq (K : Kernel X) {F : X → X} (hF : Continuous F) (n : ℕ) [NeZero n] :
    cycle μ K F n = ∫ x, steps μ K n (x,F x) ∂μ := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let G := fun (t : ZMod (n+1)) (z : X × X) =>
      K (z.1, if t = -1 then F z.2 else z.2)
    have hl : ZMod.finEquiv (n+1) (Fin.last n) = -1 := by
      rw [← neg_eq_iff_eq_neg, ← map_neg, Fin.neg_last, map_one]
    have he (i : Fin n) : ZMod.finEquiv (n+1) i.castSucc ≠ -1 := by
      rw [← hl, Ne, (ZMod.finEquiv (n+1)).injective.eq_iff]
      exact Fin.castSucc_ne_last i
    have eq : cycle μ K F (n+1) =
        ∫ z : Fin (n+1) → X, path K z (F (z 0)) ∂(Measure.pi fun _ => μ) := by
      refine (order_integral μ n G).trans ?_
      simp only [G, path, hl, ite_eq_right (he _), ite_true]
    rw [eq, split_integral μ (by unfold path; fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    simpa only [Fin.cons_zero] using integral_path μ K n x (F x)

theorem closed (K : Kernel X) (n : ℕ) [NeZero n] :
    (∫ z : ZMod n → X, ∏ i : ZMod n, K (z i,z (i+1)) ∂(Measure.pi fun _ => μ)) =
      tr μ K n := by
  simpa only [cycle, id_eq, ite_self, tr] using cycle_eq μ K continuous_id n

end WilsonScreening.Cycles

end
end

/-!
# Transport and localization of a genuine SU(2) Wilson center twist

Transport includes swaps reversing the chosen plane. The local change in
the real Wilson action has a simple sum over sites of a fixed direction
pair. This avoids identifying two actions from a picture of the sheets.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

open MeasureTheory Finset Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

namespace WilsonScreening.Twist

variable {L L' : Fin 4 → ℕ}

/-- A complete plane of plaquettes at two specified coordinates. -/
def mark (i j : Fin 4) (v : ZMod (L i)) (w : ZMod (L j)) (p : Plaquette4D L) : Bool :=
  decide (p.1.2 = (i,j) ∧ p.1.1 i = v ∧ p.1.1 j = w)

theorem mark_stack (j : Fin 4) (v : ZMod (L j)) (w : ZMod (L 0)) :
    mark 0 j w v = stack (L := L) j v w := by
  funext p
  simp [mark, stack, Prod.ext_iff, and_assoc]

private theorem perm_pair (σ : Equiv.Perm (Fin 4)) {i j i' j' : Fin 4}
    (hij : i < j) (hk : i' < j')
    (hσ : (σ i = i' ∧ σ j = j') ∨ (σ i = j' ∧ σ j = i'))
    (p : Plaquette4D L) :
    (spacetimePlaquetteEquiv σ L p).1.2 = (i',j') ↔ p.1.2 = (i,j) := by
  let q : {v : Fin 4 × Fin 4 // v.1 < v.2} := ⟨(i,j),hij⟩
  let r : {v : Fin 4 × Fin 4 // v.1 < v.2} := ⟨(i',j'),hk⟩
  have he : permOrientedPair4D σ q = r := by
    apply Subtype.ext
    change (min (σ i) (σ j),max (σ i) (σ j)) = (i',j')
    rcases hσ with ⟨h,g⟩|⟨h,g⟩
    · rw [h, g, min_eq_left hk.le, max_eq_right hk.le]
    · rw [h, g, min_eq_right hk.le, max_eq_left hk.le]
  change (permOrientedPair4D σ ⟨p.1.2,p.2⟩).1 = r.1 ↔ p.1.2 = q.1
  rw [← he, ← Subtype.ext_iff, Equiv.apply_eq_iff_eq]
  exact Subtype.ext_iff

private theorem perm_mark (σ : Equiv.Perm (Fin 4)) {i j i' j' : Fin 4}
    (hij : i < j) (hk : i' < j')
    (hσ : (σ i = i' ∧ σ j = j') ∨ (σ i = j' ∧ σ j = i'))
    (p : Plaquette4D L) :
    mark i' j' 0 0 (spacetimePlaquetteEquiv σ L p) = mark i j 0 0 p := by
  have he (k : Fin 4) : (spacetimePlaquetteEquiv σ L p).1.1 k = 0 ↔
      p.1.1 (σ.symm k) = 0 := Iff.rfl
  simp only [mark, perm_pair σ hij hk hσ, he]
  have hm (a b : Fin 4) (hab : a = b) : p.1.1 a = 0 ↔ p.1.1 b = 0 := by
    subst b
    rfl
  have hi := hm _ _ (σ.symm_apply_apply i)
  have hj := hm _ _ (σ.symm_apply_apply j)
  rcases hσ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [hi, hj]
  · simp only [hi, hj, and_comm]

variable [∀ i, NeZero (L i)]

def plane (β : ℝ) (L : Fin 4 → ℕ) [∀ k, NeZero (L k)] (i j : Fin 4) :=
  twistedPartition (L := L) β (mark i j 0 0)

theorem plane_congr [∀ i, NeZero (L' i)] (h : L = L') (β : ℝ) (i j : Fin 4) :
    plane β L i j = plane β L' i j := by
  subst L'
  rfl

theorem plane_pos (β : ℝ) (i j : Fin 4) : 0 < plane β L i j :=
  (continuous_twistedWeight β _).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (.of_compactSpace _) (fun _ => (Real.exp_pos _).le) (x := 1) (Real.exp_pos _).ne'

theorem plane_perm (β : ℝ) (σ : Equiv.Perm (Fin 4)) {i j i' j' : Fin 4}
    (hij : i < j) (hk : i' < j')
    (hσ : (σ i = i' ∧ σ j = j') ∨ (σ i = j' ∧ σ j = i')) :
    plane β L i j = plane β (spacetimePermDim σ L) i' j' := by
  have hmp : MeasurePreserving (pullSpacetimePerm 2 σ L)
      (configHaar 2 (spacetimePermDim σ L)) (configHaar 2 L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar 2)
      (spacetimePermLinkEquiv σ L).symm
  unfold plane twistedPartition
  rw [← hmp.integral_comp' (twistedWeight β (mark i j 0 0))]
  apply integral_congr_ae
  filter_upwards with U
  unfold twistedWeight
  congr 3
  apply Fintype.sum_equiv (spacetimePlaquetteEquiv σ L)
  intro p
  rw [perm_mark σ hij hk hσ]
  cases mark i j 0 0 p <;> simp [plaquetteHolonomy_pullSpacetimePerm_re_trace]

/-- A sign reversal changes a single Wilson exponent by minus beta
times the real trace, since the dimension is two. -/
private theorem change_trace (b : Bool) (g : SUN 2) :
    1 - (flip b g).1.trace.re / 2 =
    (1 - g.1.trace.re / 2) + if b then g.1.trace.re else 0 := by
  cases b <;> simp
  ring

theorem weight_change (β : ℝ) (m : Plaquette4D L → Bool) (U : GaugeConfig 2 L) :
    twistedWeight β m U =
    boltzmannWeight β U * Real.exp (-β * ∑ p, if m p then
      (plaquetteHolonomy U p).1.trace.re else 0) := by
  simp only [twistedWeight, boltzmannWeight, wilsonAction, change_trace, sum_add_distrib,
    ← Real.exp_add, Nat.cast_ofNat]
  congr 1
  ring

def plaq {i j : Fin 4} (h : i < j) (x : Site4D L) : Plaquette4D L := ⟨(x,i,j),h⟩

theorem sum_mark {i j : Fin 4} (h : i < j) (v : ZMod (L i)) (w : ZMod (L j))
    (f : Plaquette4D L → ℝ) :
    (∑ p, if mark i j v w p then f p else 0) =
      ∑ x : Site4D L, if x i = v ∧ x j = w then f (plaq h x) else 0 := by
  classical
  simp only [mark, decide_eq_true_eq, ← sum_filter]
  symm
  refine sum_bij (fun x _ => plaq h x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact congrArg (fun p => p.1.1) he
  · rintro ⟨⟨x,a,b⟩,hab⟩ hp
    obtain ⟨_, hp, ht⟩ := mem_filter.mp hp
    change (a,b) = (i,j) at hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  · intros
    rfl

theorem change_mark (β : ℝ) {i j : Fin 4} (h : i < j) (v : ZMod (L i)) (w : ZMod (L j))
    (U : GaugeConfig 2 L) :
    twistedWeight β (mark i j v w) U = boltzmannWeight β U *
      Real.exp (-β * ∑ x : Site4D L, if x i = v ∧ x j = w then
        (plaquetteHolonomy U (plaq h x)).1.trace.re else 0) := by
  rw [weight_change, sum_mark h]

end WilsonScreening.Twist

end
end

/-!
# Spatial and temporal sheets in the Wilson transfer integral

We use existing Haar coordinates on the original periodic link fields.
A temporal stack changes the outgoing slice on one closing edge. A
spatial stack multiplies the symmetric transfer kernel by half an
insertion at each endpoint.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open MeasureTheory Finset Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

namespace WilsonScreening.Twist

variable {T : ℕ} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

abbrev Tile (T : ℕ) (S : Fin 3 → ℕ) : Fin 4 → ℕ := Fin.cons T S
abbrev Slice (S : Fin 3 → ℕ) := SliceSpace S 2
abbrev Vert (S : Fin 3 → ℕ) := Site4D (sliceLengths S) → SUN 2
abbrev μS (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] := sunProductHaar 2 (SliceLink S)

/-- The real scalar kernel with temporal links integrated out. -/
def realK (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) : Cycles.Kernel (Slice S) :=
  ⟨fun z => (gaussKernel (rawWilsonSlabKernel β) z).re,
    Complex.continuous_re.comp (gaussKernel (rawWilsonSlabKernel β)).continuous⟩

theorem realK_apply (β : ℝ) (U V : Slice S) :
    realK S β (U,V) = ∫ W, slabWilsonWeight β U V W ∂vertexHaar S 2 := by
  change (gaussKernel (rawWilsonSlabKernel β) (U,V)).re = _
  rw [gaussKernel_eq_temporal_integral _ (rawWilsonSlabKernel_gaugeBoth β)]
  simp only [rawWilsonSlabKernel_withLinks, integral_complex_ofReal, Complex.ofReal_re]

private theorem raw_sym (β : ℝ) (U V : Slice S) :
    rawWilsonSlabKernel β (U,V) = rawWilsonSlabKernel β (V,U) := by
  have he : wilsonKernelEnergy U V = wilsonKernelEnergy V U := by
    apply sum_congr rfl
    intro i _
    have hs := re_trace_sun_inv (U i * (V i)⁻¹)
    simp only [mul_inv_rev, inv_inv] at hs
    rw [hs]
  simp only [rawWilsonSlabKernel_apply, he, sliceWeight_apply, Complex.star_def,
    Complex.conj_ofReal]
  ring

theorem realK_sym (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) :
    Cycles.Symmetric (realK S β) := by
  intro U V
  change (gaussKernel (rawWilsonSlabKernel β) (U,V)).re =
    (gaussKernel (rawWilsonSlabKernel β) (V,U)).re
  rw [gaussKernel_apply, gaussKernel_apply, ← integral_prod_swap]
  congr 1
  apply integral_congr_ae
  filter_upwards with g
  exact raw_sym β _ _

/-- Factorization applies equally to the unmodified weight and the
two types of twists. Only continuity of the full weight is needed. -/
theorem integrate_layers [NeZero T]
    (H : ZMod T → Slice S → Slice S → Vert S → ℝ)
    {F : GaugeConfig 2 (Tile T S) → ℝ} (hc : Continuous F)
    (he : ∀ U, F U = ∏ t, H t (spatialSliceAt U t) (spatialSliceAt U (t+1 : ZMod T))
      (temporalVertexFieldAt U t)) :
    (∫ U, F U ∂configHaar 2 (Tile T S)) =
      ∫ V : ZMod T → Slice S, (∏ t, ∫ W, H t (V t) (V (t+1)) W ∂vertexHaar S 2)
      ∂(Measure.pi fun _ => μS S) := by
  let G := fun z : (ZMod T → Vert S) × (ZMod T → Slice S) =>
    ∏ t, H t (z.2 t) (z.2 (t+1)) (z.1 t)
  have h := measurePreserving_originalTemporalSpatialEquiv (N := 2) (T := T) (S := S)
  have hi : G ∘ originalTemporalSpatialEquiv 2 T S = F := by
    funext U
    rw [Function.comp_apply, originalTemporalSpatialEquiv_apply, he]
  have hg : Integrable G ((Measure.pi fun _ : ZMod T => vertexHaar S 2).prod
      (Measure.pi fun _ : ZMod T => μS S)) := by
    apply (h.integrable_comp_emb (originalTemporalSpatialEquiv 2 T S).measurableEmbedding).mp
    rw [hi]
    exact Cycles.integrable_c hc
  rw [← hi]
  refine (h.integral_comp' G).trans ?_
  rw [integral_prod_symm G hg]
  apply integral_congr_ae
  filter_upwards with V
  exact integral_fintype_prod_eq_prod (fun t => H t (V t) (V (t+1)))

theorem ordinary_tr (T : ℕ) [NeZero T] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) :
    partitionFunction 2 (Tile T S) β = Cycles.tr (μS S) (realK S β) T := by
  have he := integrate_layers (S := S) (T := T) (fun _ => slabWilsonWeight β)
    (continuous_boltzmannWeight β)
    (boltzmannWeight_eq_temporalSpatial_product (S := S) (T := T) (N := 2) β)
  rw [partitionFunction, he, ← Cycles.closed]
  simp only [realK_apply]

/-! ## Splitting sites into space and time -/

def insert (t : ZMod T) (x : Site4D (sliceLengths S)) : Site4D (Tile T S) :=
  Fin.cons t (fun k : Fin 3 => x k.succ)

private def split (T : ℕ) (S : Fin 3 → ℕ) :
    (ZMod T × Site4D (sliceLengths S)) ≃ Site4D (Tile T S) where
  toFun p := insert p.1 p.2
  invFun x := (x 0,Fin.cons 0 (fun j : Fin 3 => x j.succ))
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact @Subsingleton.elim (ZMod 1) _ _ _
      · rfl
  right_inv x := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem sum_sites [NeZero T] (f : Site4D (Tile T S) → ℝ) :
    (∑ x, f x) = ∑ t : ZMod T, ∑ y : Site4D (sliceLengths S), f (insert t y) := by
  rw [← (split T S).sum_comp f, Fintype.sum_prod_type]
  rfl

omit [∀ k, NeZero (S k)] in
private theorem shift_time (t : ZMod T) (x : Site4D (sliceLengths S)) :
    shiftSite (insert t x) 0 = insert (t+1) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [shiftSite, insert]
    rfl
  · rw [shiftSite, Function.update_of_ne (Fin.succ_ne_zero j)]
    rfl

omit [∀ k, NeZero (S k)] in
private theorem shift_space (t : ZMod T) (x : Site4D (sliceLengths S))
    {i : Fin 4} (hi : i ≠ 0) :
    shiftSite (insert t x) i = insert t (shiftSite x i) := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [shiftSite, Function.update_of_ne (Fin.succ_ne_zero i).symm]
    rfl
  · change shiftSite (insert t x) i.succ j.succ = shiftSite x i.succ j.succ
    by_cases h : j.succ = i.succ
    · obtain rfl := Fin.succ_injective _ h
      rw [shiftSite, shiftSite, Function.update_self, Function.update_self]
      rfl
    · rw [shiftSite, shiftSite, Function.update_of_ne h, Function.update_of_ne h]
      rfl


/-! ## A center change on a spatial cut -/

def cut (e : SliceLink S) : Bool := seam 1 0 e.1

def changeSlice (U : Slice S) : Slice S := fun e => flip (cut e) (U e)

def reflection (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] : Cycles.Flip (μS S) where
  map := changeSlice
  cont := continuous_pi fun e => continuous_const.mul (continuous_apply e)
  inv U := by
    funext e
    simp [changeSlice, CenterFlux.flip_flip]
  change f := integral_mul_left_eq_self f (fun e => signElement (cut e))

omit [∀ k, NeZero (S k)] in
theorem lift_change (U : Slice S) :
    sliceLift (changeSlice U) = flipConfig (seam 1 0) (sliceLift U) := by
  funext e
  by_cases he : e.2 ≠ 0
  · simp only [sliceLift, dite_eq_left he, changeSlice, cut, flipConfig]
  · have hd : e.2 = 0 := not_not.mp he
    have hs : seam 1 0 e = false := by simp [seam, hd]
    simp only [sliceLift, dite_eq_right he, flipConfig, hs, flip_false]

theorem spatial_change (β : ℝ) (U : Slice S) :
    spatialActionOnSlice β (sliceLift (changeSlice U)) = spatialActionOnSlice β (sliceLift U) := by
  have h0 : (-1 : ZMod (sliceLengths S 0)) = 0 := @Subsingleton.elim (ZMod 1) _ _ _
  have h (p : Plaquette4D (sliceLengths S)) : boundarySign (seam 1 0) p = false := by
    rw [seam_boundary 1 (by decide), h0]
    simp
  simp only [spatialActionOnSlice, lift_change, plaquetteHolonomy_flipConfig, h, flip_false]

def cell (U V : Slice S) (W : Vert S) (e : SliceLink S) : SUN 2 :=
  W e.1.1 * V e * (W (shiftSite e.1.1 e.1.2))⁻¹ * (U e)⁻¹

omit [∀ k, NeZero (S k)] in
private theorem cell_changes (U V : Slice S) (W : Vert S) (e : SliceLink S) (a b : Bool) :
    W e.1.1 * flip a (V e) * (W (shiftSite e.1.1 e.1.2))⁻¹ * (flip b (U e))⁻¹ =
      flip (a ^^ b) (cell U V W e) := by
  have h (g k : SUN 2) (d : Bool) : g*flip d k = flip d (g*k) := by
    simpa using flip_mul false d g k
  have h' (g k : SUN 2) (d : Bool) : flip d g*k = flip d (g*k) := by
    simpa using flip_mul d false g k
  rw [h, h', flip_inv, flip_mul]
  rfl

omit [∀ k, NeZero (S k)] in
theorem cell_right (U V : Slice S) (W : Vert S) (e : SliceLink S) :
    cell U (changeSlice V) W e = flip (cut e) (cell U V W e) := by
  simpa only [cell, changeSlice, flip_false, Bool.xor_false] using cell_changes U V W e (cut e) false

omit [∀ k, NeZero (S k)] in
theorem cell_left (U V : Slice S) (W : Vert S) (e : SliceLink S) :
    cell (changeSlice U) V W e = flip (cut e) (cell U V W e) := by
  simpa only [cell, changeSlice, flip_false, Bool.false_xor] using cell_changes U V W e false (cut e)

theorem realK_moves (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) :
    Cycles.Moves (reflection S) (realK S β) := by
  intro U V
  change realK S β (changeSlice U,V) = realK S β (U,changeSlice V)
  rw [realK_apply, realK_apply]
  apply integral_congr_ae
  filter_upwards with W
  have h : temporalEnergyWithLinks (changeSlice U) V W =
      temporalEnergyWithLinks U (changeSlice V) W := by
    unfold temporalEnergyWithLinks
    apply sum_congr rfl
    intro e _
    have hc := (cell_left U V W e).trans (cell_right U V W e).symm
    unfold cell at hc
    rw [hc]
  rw [slabWilsonWeight, slabWilsonWeight, h, spatial_change, spatial_change]

theorem cut_sum (f : SliceLink S → ℝ) :
    (∑ e : SliceLink S, if cut e then f e else 0) =
    ∑ x : Site4D (sliceLengths S), if x 1 = 0 then f ⟨(x,1),show (1 : Fin 4) ≠ 0 by decide⟩ else 0 := by
  classical
  simp only [← sum_filter]
  symm
  refine sum_bij (fun x _ => (⟨(x,1),show (1 : Fin 4) ≠ 0 by decide⟩ : SliceLink S)) ?_ ?_ ?_ ?_
  · intro x hx
    have ht := (mem_filter.mp hx).2
    have h0 : x 0 = 0 := @Subsingleton.elim (ZMod 1) _ _ _
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simp [cut, seam, h0, ht]⟩
  · intro x _ y _ h
    exact congrArg (fun e => e.1.1) h
  · rintro ⟨⟨x,i⟩,hi⟩ h
    have hh := (mem_filter.mp h).2
    simp only [cut, seam, decide_eq_true_eq] at hh
    obtain ⟨rfl,_,hx⟩ := hh
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  · intros
    rfl

def cutTrace (U V : Slice S) (W : Vert S) : ℝ :=
  ∑ x : Site4D (sliceLengths S), if x 1 = 0 then
    (cell U V W ⟨(x,1),show (1 : Fin 4) ≠ 0 by decide⟩).1.trace.re else 0

theorem energy_right (U V : Slice S) (W : Vert S) :
    temporalEnergyWithLinks U (changeSlice V) W =
    temporalEnergyWithLinks U V W + cutTrace U V W := by
  have he : ∀ e : SliceLink S, 1 - (cell U (changeSlice V) W e).1.trace.re / 2 =
      (1 - (cell U V W e).1.trace.re / 2) +
      if cut e then (cell U V W e).1.trace.re else 0 := by
    intro e
    rw [cell_right]
    exact change_trace _ _
  have hk := congrArg (fun f : SliceLink S → ℝ => ∑ e, f e) (funext he)
  simp only [sum_add_distrib, cut_sum] at hk
  simpa only [temporalEnergyWithLinks, cutTrace, cell, Nat.cast_ofNat] using hk

theorem slab_right (β : ℝ) (U V : Slice S) (W : Vert S) :
    slabWilsonWeight β U (changeSlice V) W =
    slabWilsonWeight β U V W * Real.exp (-β * cutTrace U V W) := by
  rw [slabWilsonWeight, slabWilsonWeight, spatial_change, energy_right, ← Real.exp_add]
  congr 1
  ring

omit [∀ k, NeZero (S k)] in
private theorem time_cell [NeZero T] (U : GaugeConfig 2 (Tile T S)) (t : ZMod T)
    (x : Site4D (sliceLengths S)) :
    plaquetteHolonomy U (plaq (by decide : (0 : Fin 4) < 1) (insert t x)) =
      cell (spatialSliceAt U t) (spatialSliceAt U (t+1 : ZMod T))
        (temporalVertexFieldAt U t) (⟨(x,1),show (1 : Fin 4) ≠ 0 by decide⟩ : SliceLink S) := by
  change U (insert t x,0) * U (shiftSite (insert t x) 0,1) *
    (U (shiftSite (insert t x) 1,0))⁻¹ * (U (insert t x,1))⁻¹ = _
  rw [shift_time, shift_space _ _ (by decide : (1 : Fin 4) ≠ 0)]
  rfl

theorem time_sum [NeZero T] (U : GaugeConfig 2 (Tile T S)) (t : ZMod (Tile T S 0)) :
    (∑ x : Site4D (Tile T S), if x 0 = t ∧ x 1 = 0 then
      (plaquetteHolonomy U (plaq (by decide : (0 : Fin 4) < 1) x)).1.trace.re else 0) =
      cutTrace (spatialSliceAt U t) (spatialSliceAt U (t+1))
        (temporalVertexFieldAt U t) := by
  let t' : ZMod T := t
  rw [sum_sites, sum_eq_single t']
  · apply sum_congr rfl
    intro x _
    have he : (insert t' x 0 = t ∧ insert t' x 1 = 0) ↔ x 1 = 0 :=
      ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
    simp only [he, time_cell]
    rfl
  · intro a _ hat
    apply sum_eq_zero
    intro x _
    exact ite_eq_right (by exact fun h => hat h.1)
  · simp

def timeKernel (β : ℝ) (t : ZMod T) (U V : Slice S) (W : Vert S) :=
  slabWilsonWeight β U (if t = -1 then changeSlice V else V) W

theorem timeWeight [NeZero T] (β : ℝ) (U : GaugeConfig 2 (Tile T S)) :
    twistedWeight β (mark 0 1 (-1) 0) U =
      ∏ t : ZMod T, timeKernel β t (spatialSliceAt U t) (spatialSliceAt U (t+1 : ZMod T))
        (temporalVertexFieldAt U t) := by
  let e := fun t : ZMod T => Real.exp (-β * cutTrace (S := S) (spatialSliceAt U t)
    (spatialSliceAt U (t+1 : ZMod T)) (temporalVertexFieldAt U t))
  have hf : (∏ t : ZMod T, if t = -1 then e t else 1) = e (-1) := by simp
  have he := change_mark (L := Tile T S) β (by decide : (0 : Fin 4) < 1) (-1) 0 U
  have hg := time_sum U (-1)
  rw [he, hg]
  change boltzmannWeight β U * e (-1) = _
  rw [boltzmannWeight_eq_temporalSpatial_product, ← hf, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  by_cases h : t = -1
  · simp only [timeKernel, ite_eq_left h, slab_right, e]
    rfl
  · simp only [timeKernel, ite_eq_right h, mul_one]
    rfl

theorem time_tr (T : ℕ) [NeZero T] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) :
    plane β (Tile T S) 0 1 =
      Cycles.marked (reflection S) (realK S β) T := by
  rw [plane, mark_stack, ← partition_stack_eq β _ (by decide : (1 : Fin 4) ≠ 0),
    ← mark_stack]
  have hi := integrate_layers (T := T) (S := S) (timeKernel β)
    (continuous_twistedWeight β (mark 0 1 (-1) 0)) (timeWeight β)
  rw [twistedPartition, hi, Cycles.marked, ← Cycles.cycle_eq _ _ (reflection S).cont, Cycles.cycle]
  apply integral_congr_ae
  filter_upwards with V
  exact prod_congr rfl fun t _ => (realK_apply β (V t)
    (if t = -1 then changeSlice (V (t+1)) else V (t+1))).symm

theorem plane_le (T : ℕ) [NeZero T] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)]
    (β : ℝ) (he : Even T) : plane β (Tile T S) 0 1 ≤ partitionFunction 2 (Tile T S) β := by
  rw [time_tr, ordinary_tr]
  exact Cycles.marked_le _ (realK_sym S β) (realK_moves S β) (NeZero.pos T) he

theorem plane_square (T : ℕ) [NeZero T] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)]
    (β : ℝ) (he : Even T) {s : ℝ} (hs : s^2 = 1) :
    2*(partitionFunction 2 (Tile (2*T) S) β + s*plane β (Tile (2*T) S) 0 1) ≤
    (partitionFunction 2 (Tile T S) β + s*plane β (Tile T S) 0 1)^2 := by
  rw [time_tr, ordinary_tr, time_tr, ordinary_tr]
  exact Cycles.marked_square _ (realK_sym S β) (realK_moves S β) (NeZero.pos T) he hs

/-! ## A stack transverse to time -/

def trace12 (U : Slice S) : ℝ :=
  ∑ x : Site4D (sliceLengths S), if x 1 = 0 ∧ x 2 = 0 then
    (plaquetteHolonomy (sliceLift U) (plaq (by decide : (1 : Fin 4) < 2) x)).1.trace.re else 0

theorem trace12_cont (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] :
    Continuous (trace12 (S := S)) := by
  unfold trace12
  refine continuous_finsetSum _ fun x _ => ?_
  split
  · exact continuous_sun_trace_re.comp ((continuous_plaquetteHolonomy _).comp continuous_sliceLift)
  · exact continuous_const

def half (β : ℝ) (U : Slice S) := Real.exp (-β * trace12 U / 2)

theorem half_cont (β : ℝ) : Continuous (half (S := S) β) :=
  Real.continuous_exp.comp ((continuous_const.mul (trace12_cont S)).div_const _)

omit [∀ k, NeZero (S k)] in
private theorem space_cell [NeZero T] (U : GaugeConfig 2 (Tile T S)) (t : ZMod T)
    (x : Site4D (sliceLengths S)) :
    plaquetteHolonomy U (plaq (by decide : (1 : Fin 4) < 2) (insert t x)) =
      plaquetteHolonomy (sliceLift (spatialSliceAt U t : Slice S))
        (plaq (by decide : (1 : Fin 4) < 2) x) := by
  change U (insert t x,1) * U (shiftSite (insert t x) 1,2) *
    (U (shiftSite (insert t x) 2,1))⁻¹ * (U (insert t x,2))⁻¹ = _
  rw [shift_space _ _ (by decide : (1 : Fin 4) ≠ 0),
    shift_space _ _ (by decide : (2 : Fin 4) ≠ 0)]
  rfl

theorem space_sum [NeZero T] (U : GaugeConfig 2 (Tile T S)) :
    (∑ x : Site4D (Tile T S), if x 1 = 0 ∧ x 2 = 0 then
      (plaquetteHolonomy U (plaq (by decide : (1 : Fin 4) < 2) x)).1.trace.re else 0) =
      ∑ t : ZMod T, trace12 (spatialSliceAt U t : Slice S) := by
  rw [sum_sites]
  refine sum_congr rfl fun t _ => ?_
  unfold trace12
  refine sum_congr rfl fun x _ => ?_
  rw [space_cell]
  rfl

def K12 (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) : Cycles.Kernel (Slice S) :=
  ⟨fun z => half β z.1 * half β z.2 * realK S β z,
    (((half_cont β).comp continuous_fst).mul ((half_cont β).comp continuous_snd)).mul
      (realK S β).continuous⟩

theorem K12_apply (β : ℝ) (U V : Slice S) :
    K12 S β (U,V) = half β U * half β V * realK S β (U,V) := rfl

theorem K12_sym (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) :
    Cycles.Symmetric (K12 S β) := by
  intro U V
  rw [K12_apply, K12_apply, realK_sym S β U V, mul_comm (half β U)]

theorem half_product [NeZero T] (β : ℝ) (V : ZMod T → Slice S) :
    (∏ t : ZMod T, half β (V t)*half β (V (t+1))) =
    Real.exp (-β * ∑ t, trace12 (V t)) := by
  have hr : (∏ t : ZMod T, half β (V (t+1))) = ∏ t, half β (V t) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod T)) (fun t => half β (V t))
  rw [prod_mul_distrib, hr]
  unfold half
  rw [← Real.exp_sum, ← Real.exp_add, ← sum_div, ← Finset.mul_sum]
  congr 1
  ring

theorem spaceWeight [NeZero T] (β : ℝ) (U : GaugeConfig 2 (Tile T S)) :
    twistedWeight β (mark 1 2 0 0) U =
      ∏ t : ZMod T, half β (spatialSliceAt U t : Slice S) *
        half β (spatialSliceAt U (t+1 : ZMod T) : Slice S) *
        slabWilsonWeight β (spatialSliceAt U t) (spatialSliceAt U (t+1 : ZMod T))
          (temporalVertexFieldAt U t) := by
  rw [change_mark β (by decide : (1 : Fin 4) < 2), space_sum, prod_mul_distrib,
    half_product β (fun t : ZMod T => (spatialSliceAt U t : Slice S)),
    boltzmannWeight_eq_temporalSpatial_product, mul_comm]
  rfl

theorem space_tr (T : ℕ) [NeZero T] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) :
    plane β (Tile T S) 1 2 = Cycles.tr (μS S) (K12 S β) T := by
  have hi := integrate_layers (T := T) (S := S)
    (fun _ U V W => half β U * half β V * slabWilsonWeight β U V W)
    (continuous_twistedWeight β (mark 1 2 0 0)) (spaceWeight β)
  rw [plane, twistedPartition, hi, ← Cycles.closed]
  simp only [K12_apply, realK_apply, integral_const_mul]

theorem plane_long (T : ℕ) [NeZero T] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)]
    (β : ℝ) (he : Even T) :
    plane β (Tile (2*T) S) 1 2 ^ 3 ≤ plane β (Tile T S) 1 2 ^ 2 *
      plane β (Tile (2*(2*T)) S) 1 2 := by
  rw [space_tr, space_tr, space_tr]
  exact Cycles.tr_logconvex _ (K12_sym S β) (NeZero.pos T) he

end WilsonScreening.Twist

end
end

/-!
# A one-box area test for four-dimensional SU(2) Wilson theory

All data except the single smallness condition are discharged for the
actual compact-group integrals, including both twisted directions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open WilsonScreening.Twist

namespace WilsonScreening.Dyadic

variable {n : ℕ} [NeZero n] {β : ℝ}

def twisted (n : ℕ) [NeZero n] (β : ℝ) : Array4 :=
  fun a b c d => plane β (box n a b c d) 0 1

theorem plane01 (n : ℕ) [NeZero n] (β : ℝ) (a b c d : ℕ) :
    twisted n β a b c d = twisted n β b a c d := by
  have h : spacetimePermDim (Equiv.swap 0 1) (box n a b c d) = box n b a c d := by
    funext i
    fin_cases i <;> rfl
  exact (plane_perm (L := box n a b c d) β (Equiv.swap 0 1)
    (by decide : (0:Fin 4) < 1) (by decide : (0:Fin 4) < 1) (Or.inr ⟨rfl,rfl⟩)).trans
    (plane_congr h β _ _)

theorem plane23 (n : ℕ) [NeZero n] (β : ℝ) (a b c d : ℕ) :
    twisted n β a b c d = twisted n β a b d c := by
  have h : spacetimePermDim (Equiv.swap 2 3) (box n a b c d) = box n a b d c := by
    funext i
    fin_cases i <;> rfl
  exact (plane_perm (L := box n a b c d) β (Equiv.swap 2 3)
    (by decide : (0:Fin 4) < 1) (by decide : (0:Fin 4) < 1) (Or.inl ⟨rfl,rfl⟩)).trans
    (plane_congr h β _ _)

/-- Rotate the measured transverse axis to the time coordinate. -/
theorem plane02 (n : ℕ) [NeZero n] (β : ℝ) (a b c d : ℕ) :
    twisted n β a b c d = plane β (Tile (side n c) (space n b a d)) 1 2 := by
  have h : spacetimePermDim (Equiv.swap 0 2) (box n a b c d) = box n c b a d := by
    funext i
    fin_cases i <;> rfl
  exact (plane_perm (L := box n a b c d) β (Equiv.swap 0 2)
    (by decide : (0:Fin 4) < 1) (by decide : (1:Fin 4) < 2) (Or.inr ⟨rfl,rfl⟩)).trans
    (plane_congr h β _ _)

omit [NeZero n] in
theorem side_even (he : Even n) (k : ℕ) : Even (side n k) := he.mul_right _

omit [NeZero n] in
theorem twice (n a : ℕ) : side n (a+1) = 2 * side n a :=
  (side_succ n a).trans (Nat.mul_comm _ _)

theorem axial_sector (β : ℝ) (he : Even n) {s : ℝ} (hs : s^2 = 1) (a b c d : ℕ) :
    2*(ordinary 2 n β (a+1) b c d + s*twisted n β (a+1) b c d) ≤
    (ordinary 2 n β a b c d + s*twisted n β a b c d)^2 := by
  have h := plane_square (side n a) (space n b c d) β (side_even he a) hs
  have ha : Tile (2 * side n a) (space n b c d) = box n (a+1) b c d := by
    unfold box
    rw [twice]
  rw [plane_congr ha β, WilsonTransfer.partitionFunction_congr ha β] at h
  exact h

theorem transverse_sector (β : ℝ) (he : Even n) (a b c d : ℕ) :
    twisted n β a b (c+1) d ^ 3 ≤
    twisted n β a b c d ^ 2 * twisted n β a b (c+2) d := by
  rw [plane02, plane02, plane02]
  have h := plane_long (side n c) (space n b a d) β (side_even he c)
  have h1 : Tile (2 * side n c) (space n b a d) = Tile (side n (c+1)) (space n b a d) := by
    rw [twice]
  have h2 : Tile (2*(2 * side n c)) (space n b a d) =
      Tile (side n (c+2)) (space n b a d) := by
    rw [twice, twice]
  rw [plane_congr h1 β, plane_congr h2 β] at h
  exact h

theorem actual_sectors (β : ℝ) (he : Even n) :
    Sectors (ordinary 2 n β) (twisted n β) where
  pos _ _ _ _ := plane_pos β _ _
  le a b c d := plane_le (side n a) (space n b c d) β (side_even he a)
  swap01 := plane01 n β
  swap23 := plane23 n β
  odd a b c d := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      axial_sector β he (by norm_num : (-1:ℝ)^2 = 1) a b c d
  even a b c d := by
    simpa only [one_mul] using axial_sector β he (by norm_num : (1:ℝ)^2 = 1) a b c d
  trans := transverse_sector β he

/-- The first two periods are twice the base side times 2^k. Both
transverse periods have the same factor squared. -/
def tori (n k : ℕ) := box n (k+1) (k+1) (2*k+2) (2*k+2)

instance tori_ne (n k : ℕ) [NeZero n] (i : Fin 4) : NeZero (tori n k i) :=
  box_ne _ _ _ _ _ i

omit [NeZero n] in
theorem tori_even (he : Even n) (k : ℕ) (i : Fin 4) : Even (tori n k i) := by
  fin_cases i
  · exact side_even he _
  · exact side_even he _
  · exact side_even he _
  · exact side_even he _

theorem tori_large (n : ℕ) [NeZero n] (i : Fin 4) :
    Tendsto (fun k => tori n k i) atTop atTop := by
  have hl (k i : ℕ) (hi : k ≤ i) : k ≤ side n i :=
    (hi.trans (Nat.lt_two_pow_self (n := i)).le).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos n))
  apply tendsto_atTop_mono _ tendsto_id
  intro k
  fin_cases i
  · exact hl k (k+1) (by omega)
  · exact hl k (k+1) (by omega)
  · exact hl k (2*k+2) (by omega)
  · exact hl k (2*k+2) (by omega)

/-- A rational bound on the actual electric flux on growing 4D tori.
The sole finite-volume test involves the two ordinary Wilson integrals. -/
theorem one_box_flux (he : Even n) (hβ : 0 ≤ β)
    (hs : small (ordinary 2 n β)) (k : ℕ) :
    electricFlux (L := tori n k) β 1 0 ≤ (1/16)*(1/8)^(4^k : ℕ) := by
  have h := ordinary_law 2 n hβ
  have g := area h hs ((actual_sectors β he).control h) k
  unfold tube probability twisted plane at g
  rw [mark_stack] at g
  exact g

def rate (n : ℕ) : ℝ := Real.log 8 / (4*(n:ℝ)^2)

theorem rate_pos (n : ℕ) [NeZero n] : 0 < rate n := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem rate_area (n : ℕ) [NeZero n] (k : ℕ) :
    Real.exp (-(rate n * ((tori n k 1 : ℝ) * tori n k 0))) = (1/8)^(4^k : ℕ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : rate n * ((tori n k 1 : ℝ)*tori n k 0) = (↑(4^k : ℕ) : ℝ) * Real.log 8 := by
    change rate n * ((side n (k+1) : ℝ)*side n (k+1)) = _
    rw [twice, side, rate, show (4:ℕ) = 2^2 by rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    push_cast
    field_simp
    norm_num
  rw [he, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<8), one_div, inv_pow]

theorem area_rate (he : Even n) (hβ : 0 ≤ β)
    (hs : small (ordinary 2 n β)) (k : ℕ) :
    electricFlux (L := tori n k) β 1 0 ≤
      Real.exp (-(rate n * ((tori n k 1 : ℝ)*tori n k 0))) := by
  rw [rate_area]
  exact (one_box_flux he hβ hs k).trans (mul_le_of_le_one_left (by positivity) (by norm_num))


/-- Explicit finite-volume Wilson bound. The small boundary term vanishes
even at fixed lattice spacing as the torus grows around a fixed loop. -/
theorem one_box_rectangle (he : Even n) (hβ : 0 ≤ β)
    (hs : small (ordinary 2 n β)) (k : ℕ) (x : Site4D (tori n k))
    (i j : ℕ) (hi : 2*i ≤ tori n k 1) (hj : 2*j ≤ tori n k 0) :
    |rectangleMean β x 1 0 i j| ≤
      Real.exp (Real.log 4 * i / tori n k 1 - rate n * (i*j)) := by
  let Q := tori n k
  obtain ⟨s,hs'⟩ := tori_even he k 1
  obtain ⟨t,ht'⟩ := tori_even he k 0
  rw [← two_mul] at hs' ht'
  have hm := wilsonRectangle_electricFlux (by decide : (1:Fin 4) ≠ 0)
    hs' ht' hβ x i j (by omega) (by omega)
  rw [← hs', ← ht'] at hm
  have hf : 0 ≤ electricFlux (L := Q) β 1 0 := by
    have ha := electricFlux_boundary_sq ht' β 1 (by decide) 0 (fun _ => 0) continuous_const
      (by simp) (by simp) (by simp) (by simp)
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans ha) (by norm_num : (0:ℝ) < 4)
  have hb : 4 * electricFlux (L := Q) β 1 0 ≤ Real.exp (-(rate n * ((Q 1 : ℝ)*Q 0))) := by
    dsimp only [Q]
    rw [rate_area]
    linarith only [one_box_flux he hβ hs k, show 0 ≤ ((1:ℝ)/8)^(4^k : ℕ) by positivity]
  have hp : 0 < Q 1 * Q 0 := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have hq : (0:ℝ) < Q 1 := by exact_mod_cast NeZero.pos (Q 1)
  apply le_of_pow_le_pow_left₀ hp.ne' (Real.exp_pos _).le
  refine hm.trans ?_
  calc
    _ ≤ (4:ℝ)^(i*Q 0) * Real.exp (-(rate n*((Q 1:ℝ)*Q 0)))^(i*j) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) hf) hb _)
        (by positivity)
    _ = _ := by
      have h4 : (4:ℝ)^(i*Q 0) = Real.exp ((↑(i*Q 0) : ℝ)*Real.log 4) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h4, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      change (↑(i*Q 0) : ℝ) * Real.log 4 + (↑(i*j) : ℝ) * -(rate n*((Q 1:ℝ)*Q 0)) =
        (↑(Q 1*Q 0) : ℝ) * (Real.log 4 * i / Q 1 - rate n * (i*j))
      push_cast
      field_simp
      ring


/-! ## Thermodynamic limit first, then the large-loop limit -/

open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

abbrev State := ProbabilityMeasure (InfiniteGaugeConfig 2)

/-- No uniqueness of the Gibbs state is assumed. -/
def OnTori (n : ℕ) [NeZero n] (β : ℝ) (P : State) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k => wilsonPeriodicProbMeasure 2 (tori n (φ k)) β) atTop (𝓝 P)

theorem exists_state (n : ℕ) [NeZero n] (β : ℝ) :
    ∃ P : State, OnTori n β P := by
  have hc : IsSeqCompact (Set.univ : Set State) := isCompact_univ.isSeqCompact
  obtain ⟨P,_,φ,hφ,h⟩ := hc (fun k => Set.mem_univ (wilsonPeriodicProbMeasure 2 (tori n k) β))
  exact ⟨P,φ,hφ,h⟩

theorem OnTori.limit {P : State} (h : OnTori n β P) (he : Even n) :
    IsEvenPeriodicLimit 2 β P := by
  obtain ⟨φ,hφ,h⟩ := h
  exact ⟨fun k => tori n (φ k),fun k i => tori_ne n (φ k) i,
    fun k => tori_even he (φ k),fun i => (tori_large n i).comp hφ.tendsto_atTop,h⟩

theorem OnTori.rectangle {P : State} (h : OnTori n β P) (he : Even n)
    (hβ : 0 ≤ β) (hs : small (ordinary 2 n β)) (x : SiteZ4) (i j : ℕ) :
    |wilsonLoopMean P x 1 0 i j| ≤ Real.exp (-(rate n * (i*j))) := by
  obtain ⟨φ,hφ,h⟩ := h
  let Q := fun k => tori n (φ k)
  have hg (l : Fin 4) : Tendsto (fun k => Q k l) atTop atTop :=
    (tori_large n l).comp hφ.tendsto_atTop
  have hw : Tendsto (fun k => rectangleMean β (periodicLiftSite (Q k) x) 1 0 i j)
      atTop (𝓝 (wilsonLoopMean P x 1 0 i j)) := by
    have hc : Continuous fun ω : InfiniteGaugeConfig 2 =>
        (rectangleHolonomyZ4 ω x 1 0 i j).1.trace.re / (2 : ℝ) :=
      (Complex.continuous_re.comp
        (continuous_trace_rectangleHolonomyZ4 x 1 0 i j)).div_const 2
    unfold wilsonLoopMean
    rw [Nat.cast_ofNat]
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
      (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)).congr fun k => ?_
    refine (integral_wilsonPeriodicProbMeasure β hc).trans ?_
    simp only [Q, rectangleMean, SU2WilsonBessel.halfTrace, rectangleHolonomyZ4_periodicLiftConfig]
  have hz : Tendsto (fun k => Real.log 4 * i / (Q k 1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (hg 1))
  have hlim := (hz.sub_const (rate n * (i*j))).rexp
  rw [zero_sub] at hlim
  apply le_of_tendsto_of_tendsto hw.abs hlim
  filter_upwards [(hg 1).eventually_ge_atTop (2*i), (hg 0).eventually_ge_atTop (2*j)]
    with k hi hj
  exact one_box_rectangle he hβ hs (φ k) _ i j hi hj

theorem OnTori.tension {P : State} (h : OnTori n β P) (he : Even n)
    (hβ : 0 < β) (hs : small (ordinary 2 n β)) :
    rate n ≤ stringTension P 1 0 := by
  have hp := h.limit he
  have hd : (1:Fin 4) ≠ 0 := by decide
  apply ge_of_tendsto (tendsto_stringTension hp hβ hd 0)
  filter_upwards [eventually_ge_atTop ((1,1) : ℕ × ℕ)] with w hw
  have hi : (0:ℝ) < w.1 := by exact_mod_cast (show 1 ≤ w.1 from hw.1)
  have hj : (0:ℝ) < w.2 := by exact_mod_cast (show 1 ≤ w.2 from hw.2)
  have hw' := wilsonLoopMean_pos hp hβ 0 hd w.1 w.2
  have hf := Real.log_le_log hw' ((le_abs_self _).trans (h.rectangle he hβ.le hs 0 w.1 w.2))
  rw [Real.log_exp] at hf
  exact (le_div_iff₀ (mul_pos hi hj)).mpr (by linarith only [hf])

/-- One finite-volume hypothesis gives a positive string tension for a
thermodynamic state, and indeed for every subsequential limit along the
specified family, without assuming the existence of an infinite state. -/
theorem one_box (he : Even n) (hβ : 0 < β)
    (hs : small (ordinary 2 n β)) :
    ∃ P : State, IsEvenPeriodicLimit 2 β P ∧
      (∀ x i j, |wilsonLoopMean P x 1 0 i j| ≤ Real.exp (-(rate n*(i*j)))) ∧
      0 < rate n ∧ rate n ≤ stringTension P 1 0 := by
  obtain ⟨P,h⟩ := exists_state n β
  exact ⟨P,h.limit he,h.rectangle he hβ.le hs,rate_pos n,h.tension he hβ hs⟩

end WilsonScreening.Dyadic

end
end

/-!
# A wider rational basin for the one-box test

The initial window can be increased to 47/2000. We propagate to the
smaller threshold in at most eighteen iterations. These conservative
iterations are only needed near the outer edge of the basin.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace WilsonScreening.Dyadic
variable {P : Array4} {a b c d : ℕ} {x : ℝ}

theorem axial_exact (h : Law P) (hx : D P a b c d ≤ x) :
    (2-x^2)*(1+D P (a+1) b c d) ≤ 2 := by
  have hs := (D_le_iff h _ _ _ _ _).mp hx
  have he := h.fourth a b c d
  have hi : 2 * (P (a+1) b c d ^ 2 - P (a+2) b c d) ≤
      x^2 * P (a+1) b c d ^ 2 := by
    refine he.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (h.second _ _ _ _)) (by linarith only [hs]) _
  rw [one_D, ← mul_div_assoc, div_le_iff₀ (h.pos _ _ _ _)]
  linarith only [hi]

theorem edge_exact (h : Law P) (hx : D P a (a+1) b c ≤ x) (ht : x ≤ 1) :
    (2-x^2)*D P a (a+2) b c ≤ 4*x+3*x^2 := by
  have hh := D_nonneg h a (a+1) b c
  have hn := hh.trans hx
  have hp : 0 ≤ 2-x^2 := by linarith [pow_le_pow_left₀ hn ht 2]
  have hq := D_nonneg h (a+1) (a+1) b c
  have hi : 1+D P a (a+2) b c ≤ (1+x)^2*(1+D P (a+1) (a+1) b c) :=
    (lateral h a (a+1) b c).trans (by gcongr)
  linarith only [mul_le_mul_of_nonneg_left hi hp,
    mul_le_mul_of_nonneg_left (axial_exact h hx) (sq_nonneg (1+x))]

private theorem edge_linear (h : Law P) {s u v : ℝ}
    (hx : x ≤ s) (hn : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u*s ≤ 1)
    (hr : 4*u+3*u^2*s ≤ v*(2-(u*s)^2)) (hi : D P a (a+1) b c ≤ u*x) :
    D P a (a+2) b c ≤ v*x := by
  have h1 := (mul_le_mul_of_nonneg_left hx hu).trans ht
  have h2 := pow_le_pow_left₀ (mul_nonneg hu hn) h1 2
  have h3 := pow_le_pow_left₀ (mul_nonneg hu hn) (mul_le_mul_of_nonneg_left hx hu) 2
  have h4 : 4*u+3*u^2*x ≤ v*(2-(u*x)^2) := by
    linarith only [hr, mul_le_mul_of_nonneg_left h3 hv,
      mul_le_mul_of_nonneg_left hx (sq_nonneg u)]
  apply le_of_mul_le_mul_left _ (show 0 < 2-(u*x)^2 by linarith only [h2])
  linarith only [edge_exact h hi h1, mul_le_mul_of_nonneg_right h4 hn]

private theorem three_edges (h : Law P) (hx : D P a (a+1) (a+1) (a+1) ≤ x) (ht : x ≤ 0.0235) :
    D P a (a+2) (a+2) (a+2) ≤ 9.11854*x := by
  have hn := (D_nonneg h _ _ _ _).trans hx
  have h1 : D P a (a+2) (a+1) (a+1) ≤ 2.035813*x :=
    edge_linear (u := 1) h ht hn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simpa only [one_mul] using hx)
  rw [D12 h] at h1
  have h2 : D P a (a+2) (a+2) (a+1) ≤ 4.22256*x :=
    edge_linear h ht hn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h1
  rw [D23 h, D12 h] at h2
  exact edge_linear h ht hn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h2

theorem sharp_succ (h : Law P) (hx : D P a (a+1) (a+1) (a+1) ≤ x) (ht : x ≤ 0.0235) :
    D P (a+1) (a+2) (a+2) (a+2) ≤ 42.551*x^2 := by
  have hn := (D_nonneg h _ _ _ _).trans hx
  have hi := axial_exact h (three_edges h hx ht)
  have he : (9.11854:ℝ)^2 ≤ 42.551*(2-(9.11854*x)^2) := by
    linarith only [pow_le_pow_left₀ hn ht 2]
  apply le_of_mul_le_mul_left _ (show 0 < 2-(9.11854*x)^2 by linarith only [he])
  linarith only [hi, mul_le_mul_of_nonneg_right he (sq_nonneg x)]

/-- Initial one-box criterion. -/
def passes (P : Array4) := D P 0 1 1 1 ≤ (47:ℝ)/2000

def allowance (a : ℕ) : ℝ := 1/42.551 * 0.9999485^(2^a : ℕ)

theorem allowance_le (a : ℕ) : allowance a ≤ 0.0235 := by
  have hp : (0.9999485:ℝ)^(2^a : ℕ) ≤ 0.9999485 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
  unfold allowance
  linarith only [hp]

theorem sharp_decay (h : Law P) (hs : passes P) (a : ℕ) :
    D P a (a+1) (a+1) (a+1) ≤ allowance a := by
  induction a with
  | zero =>
    have hi : allowance 0 = 47/2000 := by norm_num [allowance]
    rw [hi]
    exact hs
  | succ a ih =>
    refine (sharp_succ h ih (allowance_le a)).trans ?_
    unfold allowance
    rw [pow_succ (2 : ℕ), pow_mul]
    exact le_of_eq (by ring)

private theorem slow_power {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (1 + k*(1-r))*r^k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, mul_nonneg (mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (sq_nonneg (1-r)))
      (pow_nonneg hr k), mul_nonneg (sq_nonneg (1-r)) (pow_nonneg hr k)]

theorem allowance_18 : allowance 18 ≤ 1/65536 := by
  have h1 : (0.9999485:ℝ)^32768 ≤ 0.38 := by
    have h2 := slow_power (by norm_num : (0:ℝ) ≤ 0.9999485) 32768
    exact (show ∀ u : ℝ, (1 + (↑(32768 : ℕ) : ℝ) * (1-0.9999485))*u ≤ 1 → u ≤ 0.38 from by
      intro u hu
      linarith only [hu]) _ h2
  unfold allowance
  rw [show (2:ℕ)^18 = 32768*8 by decide, pow_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 8)
    (by norm_num : (0:ℝ) ≤ 1/42.551)).trans (by norm_num)

end WilsonScreening.Dyadic

end
end

/-!
# The pressure test at arbitrary base side

Only the first ordinary comparison uses the original side. The enlarged
side is even, so the input box itself need not have even side lengths.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

namespace WilsonScreening.Dyadic

variable {n : ℕ} [NeZero n] {β : ℝ}

theorem side_mul (n k j : ℕ) : side (side n k) j = side n (k+j) := by
  unfold side
  rw [pow_add, Nat.mul_assoc]

theorem shift_box (n k a b c d : ℕ) :
    box (side n k) a b c d = box n (k+a) (k+b) (k+c) (k+d) := by
  funext i
  fin_cases i
  · exact side_mul n k a
  · exact side_mul n k b
  · exact side_mul n k c
  · exact side_mul n k d

theorem shift_ordinary (N n : ℕ) [NeZero n] (β : ℝ) (k a b c d : ℕ) :
    ordinary N (side n k) β a b c d = ordinary N n β (k+a) (k+b) (k+c) (k+d) :=
  WilsonTransfer.partitionFunction_congr (shift_box n k a b c d) β

theorem shift_seed (N : ℕ) (hβ : 0 ≤ β) (hs : passes (ordinary N n β)) :
    small (ordinary N (side n 18) β) := by
  have hd := sharp_decay (ordinary_law N n hβ) hs 18
  unfold small D
  rw [shift_ordinary, shift_ordinary]
  exact hd.trans allowance_18

theorem side18_even (n : ℕ) : Even (side n 18) := by
  rw [twice]
  exact even_two_mul _

theorem one_box_wide (hβ : 0 < β) (hs : passes (ordinary 2 n β)) :
    ∃ P : State, IsEvenPeriodicLimit 2 β P ∧
      (∀ x i j, |wilsonLoopMean P x 1 0 i j| ≤ Real.exp (-(rate (side n 18)*(i*j)))) ∧
      0 < rate (side n 18) ∧ rate (side n 18) ≤ stringTension P 1 0 :=
  one_box (side18_even n) hβ (shift_seed 2 hβ.le hs)

end WilsonScreening.Dyadic

end
end
/-!
# Sending the three spatial sizes to infinity at fixed time period

Retain the circumference 2^(k+1) n in direction 1. All other lengths double.
The flux exponent for each doubled length in direction 0 remains a constant
times this *fixed* circumference. The resulting estimate on normalized
Polyakov correlations will not involve the self energy of a test charge.

For one-box area arguments see also the working manuscripts at
DrEli7/yang-mills-lattice-notes (vortex), SYLforge/yang-mills-spectral-tests
(center-area), and the SU(2) formal result of Rémondière, Zenodo 25706991.
The static-quark inequality used here is Tomboulis--Yaffe, Appendix I.C.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge

open WilsonScreening.Twist

namespace WilsonScreening.Dyadic

section SpatialGrowth

variable {P p : Array4}

/-- The second coordinate stays fixed as m increases. -/
def fixedTime (p : Array4) (k m : ℕ) : ℝ :=
  p (k+1+m) (k+1) (2*k+2+m) (2*k+2+m)

theorem spatial_step (h : Law P) (hs : small P) (g : Control P p) (k m : ℕ) :
    fixedTime p k (m+1) ≤ 10 * fixedTime p k m ^ 2 + 6 * err (2*k+1+m) := by
  have hb := elongated h hs (a := k+1+m) (b := k+1) (k := k)
    (by omega) (by omega) (by omega)
  have hd := hb.trans (loss_le _ _ (by omega))
  rw [show k+1+m+1+k = 2*k+2+m by omega] at hd
  have hi := g.short (k+1+m) (k+1) (2*k+2+m) (2*k+2+m)
  have hj := long_pair (a := k+1+m+1) (b := k+1) (c := 2*k+1+m)
    h hs g (by omega) (by omega) (by omega) (by omega)
  rw [show 2*k+1+m+2 = 2*k+2+(m+1) by omega, show 2*k+1+m+1 = 2*k+2+m by omega] at hj
  unfold fixedTime
  rw [← Nat.add_assoc (k+1) m 1]
  linarith only [hi, hj, mul_le_mul_of_nonneg_right hd (sq_nonneg
    (p (k+1+m) (k+1) (2*k+2+m) (2*k+2+m))), sq_nonneg (p (k+1+m) (k+1) (2*k+2+m) (2*k+2+m))]

private theorem spatial_error (k m : ℕ) :
    err (2*k+1+m) ≤ 1/4096 * ((1/8:ℝ)^(4^k * 2^m : ℕ))^2 := by
  have hi : (1/64:ℝ)^(4^k * 2^m : ℕ) ≤ 1/64 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
  have hh : 2^(2*k+1+m) = 2*((4:ℕ)^k * 2^m) := by
    rw [pow_add, pow_succ, pow_mul, show (2:ℕ)^2 = 4 by rfl]
    ring
  unfold err
  rw [hh, pow_mul]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (1/1024)^2)
    (by norm_num : (1/1024:ℝ)^2 ≤ (1/64)*(1/8)^2) (4^k * 2^m : ℕ)
  rw [mul_pow, ← pow_mul (1/8:ℝ), Nat.mul_comm 2, pow_mul (1/8:ℝ) _ 2] at hp
  linarith only [hp, mul_le_mul_of_nonneg_right hi (sq_nonneg ((1/8:ℝ)^(4^k * 2^m : ℕ)))]

theorem spatial_area (h : Law P) (hs : small P) (g : Control P p) (k m : ℕ) :
    fixedTime p k m ≤ 1/16 * (1/8)^(4^k * 2^m : ℕ) := by
  induction m with
  | zero =>
    rw [pow_zero, mul_one]
    exact area h hs g k
  | succ m ih =>
    have hp : 0 ≤ fixedTime p k m := g.nonneg _ _ _ _
    rw [pow_succ (2:ℕ) m, ← Nat.mul_assoc, pow_mul (1/8:ℝ)]
    linarith only [spatial_step h hs g k m, spatial_error k m, pow_le_pow_left₀ hp ih 2,
      sq_nonneg ((1/8:ℝ)^(4^k * 2^m : ℕ))]

end SpatialGrowth

def cylinder (n k m : ℕ) := box n (k+1+m) (k+1) (2*k+2+m) (2*k+2+m)

instance cylinder_ne (n k m : ℕ) [NeZero n] (i : Fin 4) : NeZero (cylinder n k m i) :=
  box_ne _ _ _ _ _ i

/-- Circumference along the time circle, independent of all spatial lengths. -/
def circumference (n k : ℕ) := side n (k+1)

theorem cylinder_length (n k m : ℕ) :
    cylinder n k m 0 = circumference n k * 2^m := by
  change side n (k+1+m) = side n (k+1) * 2^m
  rw [side, side, pow_add, mul_assoc]

theorem cylinder_even {n : ℕ} (he : Even n) (k m : ℕ) (i : Fin 4) :
    Even (cylinder n k m i) := by
  fin_cases i
  · exact side_even he _
  · exact side_even he _
  · exact side_even he _
  · exact side_even he _

variable {n : ℕ} [NeZero n] {β : ℝ}

theorem circumference_pos (n k : ℕ) [NeZero n] : 0 < circumference n k :=
  NeZero.pos (side n (k+1))

theorem cylinder_large (n k : ℕ) [NeZero n] {i : Fin 4} (hi : i ≠ 1) :
    Tendsto (fun m => cylinder n k m i) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro m
  have hs (a : ℕ) (ha : m ≤ a) : m ≤ side n a :=
    (ha.trans (Nat.lt_two_pow_self (n := a)).le).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos n))
  fin_cases i
  · exact hs (k+1+m) (by omega)
  · exact (hi rfl).elim
  · exact hs (2*k+2+m) (by omega)
  · exact hs (2*k+2+m) (by omega)

theorem cylinder_flux (he : Even n) (hβ : 0 ≤ β)
    (hs : small (ordinary 2 n β)) (k m : ℕ) :
    electricFlux (L := cylinder n k m) β 1 0 ≤
      1/16 * Real.exp (-(rate n * (circumference n k * (cylinder n k m 0:ℝ)))) := by
  have h := ordinary_law 2 n hβ
  have hh := spatial_area h hs ((actual_sectors β he).control h) k m
  unfold fixedTime probability twisted plane at hh
  rw [mark_stack] at hh
  have hz := congrArg (fun t : ℝ => t^(2^m : ℕ)) (rate_area n k)
  simp only [← Real.exp_nat_mul, ← pow_mul] at hz
  have hw : ((↑(2^m:ℕ) : ℝ) * -(rate n * ((tori n k 1 : ℝ) * tori n k 0))) =
      -(rate n * (circumference n k * (cylinder n k m 0:ℝ))) := by
    rw [cylinder_length, Nat.cast_mul]
    change (↑(2^m:ℕ):ℝ) * -(rate n*((circumference n k:ℝ) * circumference n k)) = _
    ring
  rw [hw] at hz
  rw [hz]
  exact hh

/-- Normalized two-Polyakov-line mean, with the two lines winding in axis 1. -/
def poly (n k m : ℕ) [NeZero n] (β : ℝ) (r : ℕ) : ℝ :=
  correlation (L := cylinder n k m) β 1 0 (r : ZMod (cylinder n k m 0))

theorem poly_upper (he : Even n) (hβ : 0 ≤ β) (hs : small (ordinary 2 n β))
    (k m r : ℕ) (hr : 2*r ≤ cylinder n k m 0) :
    |poly n k m β r| ≤ Real.exp (-(rate n * (circumference n k:ℝ))) ^ r := by
  obtain ⟨M,hM⟩ := cylinder_even he k m 0
  rw [← two_mul] at hM
  have hf : 4 * electricFlux (L := cylinder n k m) β 1 0 ≤
      Real.exp (-(rate n * (circumference n k:ℝ))) ^ (2*M) := by
    rw [← Real.exp_nat_mul, ← hM, mul_neg,
      show (↑(cylinder n k m 0) : ℝ) * (rate n * circumference n k) =
        rate n * (circumference n k * (cylinder n k m 0:ℝ)) by ring]
    linarith only [cylinder_flux he hβ hs k m, Real.exp_pos
      (-(rate n * (circumference n k * (cylinder n k m 0:ℝ))))]
  exact tomboulisYaffe_static_rate hM hβ 1 (by decide) 0 (Real.exp_pos _).le hf r (by omega)

end WilsonScreening.Dyadic

end
end
