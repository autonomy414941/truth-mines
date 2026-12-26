module

public import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Bounds on a logarithmic scale

We use one ultrafilter on any putative sequence of counterexamples. Thus we
can choose a worst correlation, take limits of the logarithmic local lengths,
and repeat, without changing the sequence or any of the limiting exponents.
The height is the logarithm of the *global* large parameter.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real

structure Scale where
  u : Ultrafilter ℕ
  H : ℕ → ℝ
  large : Tendsto H (u : Filter ℕ) atTop

namespace Scale

variable (L : Scale)

abbrev F := (L.u : Filter ℕ)

def X (a : ℝ) (n : ℕ) := exp (a * L.H n)

theorem positive (a : ℝ) (n : ℕ) : 0 < L.X a n := exp_pos _

theorem pos : ∀ᶠ n in L.F, 0 < L.H n := L.large.eventually_gt_atTop _

theorem big {a : ℝ} (ha : 0 < a) : Tendsto (L.X a) L.F atTop :=
  tendsto_exp_atTop.comp (L.large.const_mul_atTop ha)

theorem plus (a b : ℝ) (n : ℕ) : L.X (a+b) n = L.X a n * L.X b n := by
  rw [X, add_mul, exp_add, X, X]

theorem negative (a : ℝ) (n : ℕ) : L.X (-a) n = (L.X a n)⁻¹ := by
  rw [X, neg_mul, exp_neg, X]

@[simp] theorem X_zero (n : ℕ) : L.X 0 n = 1 := by simp [X]

theorem less {a b : ℝ} (h : a < b) : ∀ᶠ n in L.F, L.X a n < L.X b n := by
  filter_upwards [L.pos] with n hn using exp_lt_exp.mpr (mul_lt_mul_of_pos_right h hn)

/-- Upper bound with an arbitrarily small fixed loss in the exponent. -/
def Upper (f : ℕ → ℝ) (a : ℝ) : Prop := ∀ b, a < b → ∀ᶠ n in L.F, f n ≤ L.X b n

/-- A positive scale with a limiting exponent. -/
structure Size (f : ℕ → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ n in L.F, 0 < f n
  lim : Tendsto (fun n => log (f n) / L.H n) L.F (𝓝 a)

variable {L} {a b c : ℝ} {f g : ℕ → ℝ}

theorem Upper.weaken (h : L.Upper f a) (e : a ≤ b) : L.Upper f b :=
  fun d hd => h d (lt_of_le_of_lt e hd)

theorem Upper.mono (h : L.Upper f a) (e : ∀ᶠ n in L.F, g n ≤ f n) : L.Upper g a := by
  intro d hd
  filter_upwards [e, h d hd] with n en hn using en.trans hn

theorem Upper.mul (h : L.Upper f a) (k : L.Upper g b)
    (hf : ∀ᶠ n in L.F, 0 ≤ f n) (hg : ∀ᶠ n in L.F, 0 ≤ g n) :
    L.Upper (fun n => f n * g n) (a + b) := by
  intro d hd
  let e := (d - (a+b))/2
  have he : 0 < e := by dsimp [e]; linarith
  filter_upwards [h (a+e) (by linarith), k (b+e) (by linarith), hf, hg]
    with n hn kn hfn hgn
  refine (mul_le_mul hn kn hgn (hfn.trans hn)).trans_eq ?_
  rw [← plus, show a + e + (b + e) = d by dsimp [e]; ring]

theorem Upper.add (h : L.Upper f a) (k : L.Upper g a) :
    L.Upper (fun n => f n + g n) a := by
  intro d hd
  obtain ⟨e, he, he'⟩ := exists_between hd
  filter_upwards [h e he, k e he, (L.big (sub_pos.mpr he')).eventually_ge_atTop 2]
    with n hn kn h2
  have heq : L.X d n = L.X (d-e) n * L.X e n := by rw [← plus, sub_add_cancel]
  rw [heq]
  nlinarith [L.positive e n]

theorem Upper.sq (h : L.Upper (fun n => f n ^ 2) a) : L.Upper f (a/2) := by
  intro d hd
  filter_upwards [h (d+d) (by linarith)] with n hn
  rw [plus] at hn
  nlinarith [L.positive d n]

theorem Upper.lt (h : L.Upper f a) (hab : a < b) : ∀ᶠ n in L.F, f n < L.X b n := by
  obtain ⟨d, h₁, h₂⟩ := exists_between hab
  filter_upwards [h d h₁, L.less h₂] with n hn hn' using lt_of_le_of_lt hn hn'

theorem upper_const (L : Scale) (z : ℝ) : L.Upper (fun _ => z) 0 :=
  fun _ hd => (L.big hd).eventually_ge_atTop z

theorem upper_zero (L : Scale) (a : ℝ) : L.Upper (fun _ => 0) a :=
  fun b _ => Eventually.of_forall fun n => (L.positive b n).le

theorem Upper.const_mul (h : L.Upper f a) (z : ℝ) (hz : 0 ≤ z) :
    L.Upper (fun n => z * f n) a := by
  intro d hd
  obtain ⟨e, he, he'⟩ := exists_between hd
  filter_upwards [h e he, (L.big (sub_pos.mpr he')).eventually_ge_atTop z] with n hn hz'
  exact (mul_le_mul_of_nonneg_left hn hz).trans
    ((mul_le_mul_of_nonneg_right hz' (L.positive e n).le).trans_eq (by rw [← plus, sub_add_cancel]))

theorem Size.upper (h : L.Size f a) : L.Upper f a := by
  intro b hb
  filter_upwards [h.pos, L.pos, h.lim.eventually_le_const hb] with n hf hn he
  exact (log_le_iff_le_exp hf).mp ((div_le_iff₀ hn).mp he)

theorem Size.lower (h : L.Size f a) (hb : b < a) : ∀ᶠ n in L.F, L.X b n ≤ f n := by
  filter_upwards [h.pos, L.pos, h.lim.eventually_const_le hb] with n hf hn he
  exact (le_log_iff_exp_le hf).mp ((le_div_iff₀ hn).mp he)

theorem Size.le (h : L.Size f a) (k : L.Upper f b) : a ≤ b := by
  by_contra! h'
  obtain ⟨d,hd,hd'⟩ := exists_between h'
  obtain ⟨n,h₁,h₂⟩ := ((h.lower hd').and (k.lt hd)).exists
  exact h₂.not_ge h₁

theorem Size.mul (h : L.Size f a) (k : L.Size g b) :
    L.Size (fun n => f n * g n) (a+b) := by
  refine ⟨?_, (h.lim.add k.lim).congr' ?_⟩
  · filter_upwards [h.pos,k.pos] with n hf hg using mul_pos hf hg
  · filter_upwards [h.pos,k.pos] with n hf hg using by
      simp only [log_mul hf.ne' hg.ne', add_div]

theorem Size.div (h : L.Size f a) (k : L.Size g b) :
    L.Size (fun n => f n / g n) (a-b) := by
  refine ⟨?_, (h.lim.sub k.lim).congr' ?_⟩
  · filter_upwards [h.pos,k.pos] with n hf hg using div_pos hf hg
  · filter_upwards [h.pos,k.pos] with n hf hg using by
      simp only [log_div hf.ne' hg.ne', sub_div]

theorem Size.inv (h : L.Size f a) : L.Size (fun n => (f n)⁻¹) (-a) := by
  refine ⟨h.pos.mono fun _ hn => inv_pos.mpr hn, h.lim.neg.congr' ?_⟩
  exact Eventually.of_forall fun n => by simp only [log_inv, neg_div]

theorem Size.sqrt (h : L.Size f a) : L.Size (fun n => √(f n)) (a/2) := by
  refine ⟨h.pos.mono fun _ hn => Real.sqrt_pos.2 hn, (h.lim.div_const 2).congr' ?_⟩
  filter_upwards [h.pos] with n hn
  rw [Real.log_sqrt hn.le]
  ring

theorem size_const (L : Scale) {z : ℝ} (hz : 0 < z) : L.Size (fun _ => z) 0 :=
  ⟨Eventually.of_forall fun _ => hz, L.large.const_div_atTop (log z)⟩

theorem size_X (L : Scale) (z : ℝ) : L.Size (L.X z) z := by
  refine ⟨Eventually.of_forall (L.positive z), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [L.pos] with n hn
  rw [X, log_exp, mul_div_cancel_right₀ _ hn.ne']

theorem Size.congr (h : L.Size f a) (e : ∀ᶠ n in L.F, f n = g n) : L.Size g a := by
  refine ⟨?_, h.lim.congr' ?_⟩
  · filter_upwards [e, h.pos] with n en hn using en ▸ hn
  · filter_upwards [e] with n en using by rw [en]

theorem extract (hf : ∀ᶠ n in L.F, 0 < f n) (h : L.Upper f a)
    (hi : L.Upper (fun n => (f n)⁻¹) b) :
    ∃ d, -b ≤ d ∧ d ≤ a ∧ L.Size f d := by
  let u := fun n => log (f n) / L.H n
  have hu : (L.u.map u : Filter ℝ) ≤ 𝓟 (Set.Icc (-(b+1)) (a+1)) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    change ∀ᶠ x in map u L.F, x ∈ Set.Icc (-(b+1)) (a+1)
    rw [eventually_map]
    filter_upwards [hf, L.pos, h (a+1) (by linarith), hi (b+1) (by linarith)]
      with n fn hn en invn
    have h₁ := (log_le_iff_le_exp fn).mpr en
    have h₂ := (log_le_iff_le_exp (inv_pos.mpr fn)).mpr invn
    rw [log_inv] at h₂
    exact ⟨(le_div_iff₀ hn).2 (by linarith), (div_le_iff₀ hn).2 h₁⟩
  obtain ⟨d,_,hd⟩ := isCompact_Icc.ultrafilter_le_nhds _ hu
  rw [Ultrafilter.coe_map] at hd
  have hsize : L.Size f d := ⟨hf,hd⟩
  exact ⟨d, by linarith [hsize.inv.le hi], hsize.le h, hsize⟩

end Scale

end TruthMines.Results.SubWeyl
