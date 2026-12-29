module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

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
