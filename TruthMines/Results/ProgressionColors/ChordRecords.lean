module

public import TruthMines.Results.ProgressionColors.QuadraticCuts
public import TruthMines.Results.ProgressionColors.Spread

/-!
# Comparing inner and outer vertices at one scale

First apply sparse word separation on a replicated vector. Each copy
places a different cut within the same periodic quadratic. Next compare
each outer vertex with its adjacent inner vertex. In at least one of
the two comparisons the selector must detect a large rise.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors.Chord

open Finset Real
open scoped Classical

variable {l p t n a b : ℕ}

abbrev copies (l : ℕ) := (l+1)*2
abbrev Guard (l p t : ℕ) := SpreadTag (p*copies l) t

def angle (s : Fin t) (v : ℝ) : ℝ := v / width t + shift s + offset t

private lemma width_ge (ht : 0 < t) : 1 ≤ width t := by
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  exact one_le_mul_of_one_le_of_one_le ht1 (by simpa using sqrt_le_sqrt ht1)

/-- A single shift for every cut of every coordinate, fixed before the step is given. -/
theorem guard_exists (hp : 0 < p) (ht : 0 < t) (hn : n = p*t) (l : ℕ) :
    ∃ c : (Fin n → ℝ) → Guard l p t, ∀ y z g : Fin n → ℝ,
      ∑ i, g i ^ 2 ≤ 4*(n:ℝ) → (∀ i, z i = y i + g i) → c y = c z →
      ∀ i, Match l (angle (c y).1 (y i)) (angle (c y).1 (z i)) := by
  have : NeZero n := ⟨by rw [hn]; positivity⟩
  have hcard : Fintype.card (Fin n × Cuts l) = p*copies l*t := by
    simp [Cuts,copies,hn]; ring
  obtain ⟨C,hC⟩ := spread_floor ht hcard
  let V (v : Fin n → ℝ) (i : Fin n × Cuts l) := v i.1 + width t*cut i.2
  refine ⟨fun v => C (V v),fun y z g hg hz he i j => ?_⟩
  let G (i : Fin n × Cuts l) := g i.1
  have hv : V z = V y + G := by funext a; simp [V,G,hz]; ring
  have hG : ∑ i, G i^2 ≤ 4*((p*copies l:ℕ)*(t:ℝ)) := by
    rw [Fintype.sum_prod_type_right]
    simp only [G,sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Cuts l) = copies l by
      simp [Cuts,copies]]
    apply (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (copies l))).trans
    rw [hn]; push_cast; exact le_of_eq (by ring)
  change C (V y) = C (V z) at he
  rw [hv] at he
  have ho := hC (V y) G hG he (i,j)
  rw [←hv] at ho
  have hw : width t ≠ 0 := (zero_lt_one.trans_le (width_ge ht)).ne'
  have ee (v : Fin n → ℝ) :
      V v (i,j)/width t + shift (C (V y)).1 + offset t =
        angle (C (V y)).1 (v i) + cut j := by
    simp only [angle,V,add_div,mul_div_cancel_left₀ _ hw]; ring
  rwa [ee,ee] at ho

def M (t : ℕ) := 16*t^3
def modSize (n t : ℕ) := 10000*n*t^3+1

abbrev Readings (n a t : ℕ) := Fin a → Fin n × Fin (modSize n t)

def readout (t : ℕ) (v : Fin n → ℝ) (f : Fin a → Fin n) : Readings n a t :=
  fun i => (f i,wrap _ (Nat.succ_pos _) (8*M t*v (f i)))

lemma recorded {x y g : Fin n → ℝ} {f f' : Fin a → Fin n} {c : ℝ}
    (ht : 0 < t) (hc : 1 ≤ c) (hu : c ≤ 3) (hd : ∀ i, y i = x i + c*g i)
    (hg : ∑ i, g i ^ 2 ≤ 4*(n:ℝ)) (he : readout t x f = readout t y f') (i : Fin a) :
    8*(M t:ℝ)*|g (f i)| ≤ 1 := by
  have hpos : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt (f i).isLt
  have hM : 0 < (M t:ℝ) := by unfold M; positivity
  have hf : f i = f' i := congrArg Prod.fst (congrFun he i)
  have hw : wrap (modSize n t) (Nat.succ_pos _) (8*M t*x (f i)) =
      wrap _ (Nat.succ_pos _) (8*M t*y (f' i)) := congrArg Prod.snd (congrFun he i)
  rw [←hf] at hw
  have hdist : |8*(M t:ℝ)*x (f i) - 8*M t*y (f i)| = 8*M t*(c*|g (f i)|) := by
    rw [← mul_sub, hd,sub_add_cancel_left,abs_mul,abs_neg,
      abs_of_pos (by positivity : 0 < 8*(M t:ℝ)),abs_mul,
      abs_of_pos (show 0 < c by linarith)]
  have hbd : 8*(M t:ℝ)*(c*|g (f i)|) + 1 ≤ modSize n t := by
    have hu' : c*|g (f i)| ≤ 15*(n:ℝ) := by
      have hh := individual (p:=n) (t:=1) g (by simpa using hg) (f i)
      push_cast at hh
      nlinarith [abs_nonneg (g (f i))]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 8*(M t:ℝ))) 1).trans
    unfold M modSize
    push_cast
    linarith [show 0 ≤ (n:ℝ)*t^3 by positivity]
  have hi := floor_close (wrap_eq _ hw (by rw [hdist]; exact hbd))
  rw [hdist] at hi
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hc)
    (by positivity)).trans hi

def values (s : Fin t) (x : Fin n → ℝ) (i : Fin n) := score (angle s (x i))

lemma close_values {x y g : Fin n → ℝ} (s : Fin t) {i : Fin n}
    (hd : |x i - y i| = |g i|)
    (h : 8*(M t:ℝ)*|g i| ≤ 1) : values s x i - values s y i ≤ (M t:ℝ)⁻¹ := by
  have ht := Nat.zero_lt_of_lt s.isLt
  have hM : 1 ≤ (M t:ℝ) := by exact_mod_cast (show 0 < M t by unfold M; positivity)
  have hp : (0:ℝ) < M t := by linarith
  have h' : |angle s (x i) - angle s (y i)| ≤ 1/(2*(M t:ℝ)) := by
    unfold angle
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,←sub_div,abs_div,hd,
      abs_of_pos (zero_lt_one.trans_le (width_ge ht))]
    apply (div_le_self (abs_nonneg _) (width_ge ht)).trans
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  exact (continuous_score h' (div_le_self (by norm_num) (by linarith))).trans_eq (by field_simp)

/-- The sum of the two rises pays twice the selector threshold. -/
lemma total_gain {j : ℕ} (hj : 1 ≤ j) (ht : t = 4^j) (s : Fin t)
    {x y z w g : Fin n → ℝ} (hlo : (n:ℝ) ≤ ∑ i, g i^2)
    (hy : ∀ i, y i = x i + g i) (hz : ∀ i, z i = y i + g i) (hw : ∀ i, w i = z i + g i)
    (hm : ∀ i, Match (10*j) (angle s (y i)) (angle s (z i))) :
    2*((n:ℝ)*(4*(M t:ℝ)⁻¹)) ≤
      (∑ i, values s x i) + (∑ i, values s w i) - (∑ i, values s y i) - ∑ i, values s z i := by
  have ht4 : (4:ℝ) ≤ t := by
    exact_mod_cast (show 4 ≤ t by rw [ht]; simpa using Nat.pow_le_pow_right (by decide : 0<4) hj)
  have ht0 : (0:ℝ) < t := by linarith
  have hscale : delta (10*j) ≤ (M t:ℝ)⁻¹ := by
    have hc : (M t:ℝ) ≤ 2^(10*j) := by
      have he : (2:ℝ)^(10*j) = (t:ℝ)^5 := by
        rw [ht,Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ)=2^2 by norm_num,
          ←pow_mul,←pow_mul,show 10*j = 2*(j*5) by ring]
      rw [he,show (t:ℝ)^5 = t^2*(t:ℝ)^3 by ring]
      unfold M
      push_cast
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rw [delta,←one_div]
    exact one_div_le_one_div_of_le (by unfold M; push_cast; positivity) hc
  have hi (i : Fin n) : 4*(g i/width t)^2 ≤
      values s x i + values s w i - values s y i - values s z i + 8*delta (10*j) := by
    apply four_scores (hm i) <;> unfold angle <;> simp only [hw,hz,hy,add_div] <;> ring
  have hs := sum_le_sum (s:=univ) fun i _ => hi i
  simp only [div_pow,←mul_sum,←sum_div,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : width t ^ 2 = (t:ℝ)^3 := by
    rw [width,mul_pow,Real.sq_sqrt ht0.le]; ring
  rw [he] at hs
  have hl := div_le_div_of_nonneg_right hlo (by positivity : (0:ℝ) ≤ t^3)
  have hm' : (M t:ℝ)⁻¹ = (1/(t:ℝ)^3)/16 := by unfold M; push_cast; field_simp
  have hh := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α:=ℝ) n)
  rw [hm'] at hh ⊢
  have hnn : (0:ℝ) ≤ (n:ℝ)/t^3 := by positivity
  simp only [div_eq_mul_inv] at hh hs hl hnn ⊢
  linarith only [hs,hl,hh,hnn]

abbrev InnerTag (j p t n a : ℕ) := Guard (10*j) p t × Readings n a t
abbrev OuterTag (t n b : ℕ) := Fin t → Readings n b t

/-- At the active scale the inner record chooses a single shift. The outer
record supplies a short list at each shift, including that one. -/
theorem one_scale {j : ℕ} (hj : 1 ≤ j) (ht : t = 4^j) (hp : 0 < p) (hn : n = p*t)
    (hs : Selector.Scores n a b (M t:ℝ)⁻¹) :
    ∃ (I : (Fin n → ℝ) → InnerTag j p t n a) (O : (Fin n → ℝ) → OuterTag t n b),
    ∀ x y z w g : Fin n → ℝ, (n:ℝ) ≤ ∑ i, g i^2 → ∑ i, g i^2 ≤ 4*(n:ℝ) →
      (∀ i, y i = x i + g i) → (∀ i, z i = y i + g i) → (∀ i, w i = z i + g i) →
      I y = I z → O x = O w → False := by
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨C,hC⟩ := guard_exists hp ht0 hn (10*j)
  obtain ⟨L,R,hLR⟩ := hs
  let I (v : Fin n → ℝ) := (C v, readout t v (L (values (C v).1 v)))
  let O (v : Fin n → ℝ) (s : Fin t) := readout t v (R (values s v))
  refine ⟨I,O,fun x y z w g hlo hhi hy hz hw hI hO => ?_⟩
  have hcy : C y = C z := congrArg Prod.fst hI
  let s := (C y).1
  have hl : readout t y (L (values s y)) = readout t z (L (values s z)) := by
    have h : readout t y (L (values (C y).1 y)) =
        readout t z (L (values (C z).1 z)) := congrArg Prod.snd hI
    rwa [←hcy] at h
  have hr : readout t x (R (values s x)) = readout t w (R (values s w)) := congrFun hO s
  have hw' (i) : w i = x i + 3*g i := by rw [hw,hz,hy]; ring
  have hz' (i) : z i = y i + 1*g i := by simpa using hz i
  let small (i : Fin n) := 8*(M t:ℝ)*|g i| ≤ 1
  have hly (i) : small (L (values s y) i) := recorded ht0 le_rfl (by norm_num) hz' hhi hl i
  have hlz (i) : small (L (values s z) i) := by
    have he := hly i
    rwa [show L (values s y) i = L (values s z) i from congrArg Prod.fst (congrFun hl i)] at he
  have hrx (i) : small (R (values s x) i) := recorded ht0 (by norm_num) le_rfl hw' hhi hr i
  have hrw (i) : small (R (values s w) i) := by
    have he := hrx i
    rwa [show R (values s x) i = R (values s w) i from congrArg Prod.fst (congrFun hr i)] at he
  have bad (u v : Fin n → ℝ)
      (hd : ∀ i, |v i - u i| = |g i|) (hL : ∀ i, small (L (values s u) i))
      (hR : ∀ i, small (R (values s v) i)) :
      (∑ i, values s v i) - ∑ i, values s u i < (n:ℝ)*(4*(M t:ℝ)⁻¹) := by
    rw [←sum_sub_distrib]
    apply lt_of_not_ge
    intro h
    exact hLR _ _ (fun i => range_score _) (fun i => range_score _) h
      (fun i => close_values s (hd _) (hL i)) (fun i => close_values s (hd _) (hR i))
  have hgain := total_gain hj ht s hlo hy hz hw (hC y z g hhi hz hcy)
  have hxy := bad y x (fun i => by rw [hy,sub_add_cancel_left,abs_neg]) hly hrx
  have hwz := bad z w (fun i => by rw [hw,add_sub_cancel_left]) hlz hrw
  linarith only [hgain,hxy,hwz]

end TruthMines.Results.ProgressionColors.Chord
