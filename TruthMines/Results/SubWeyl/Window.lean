module

public import TruthMines.Results.SubWeyl.Growth
public import TruthMines.Results.SubWeyl.Cauchy

/-!
# Products of local windows on the two embeddings

Only the product of the side lengths enters the count. In particular
a short *single* side causes no loss of uniformity.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Finset
open scoped ComplexConjugate

abbrev Window := ℕ → ℝ → ℂ

def delta (f : Window) (h : ℕ → ℝ) : Window :=
  fun n x => f n (x+h n) * conj (f n x)

def weight (A : Angle) (B : Frame) (f g : ℝ → ℂ) (z : Points) :=
  f (B.x A z) * g (B.y A z)

def total (A : Angle) (B : ℕ → Frame) (f g : Window) (n : ℕ) :=
  ∑' z, weight A (B n) (f n) (g n) z

def volume (B : ℕ → Frame) (n : ℕ) := (B n).vol

theorem change_weight (A : Angle) (B : ℕ → Frame) (f g : Window) (h : ℕ → Points)
    (n : ℕ) : corr (weight A (B n) (f n) (g n)) (h n) =
    total A B (delta f fun i => (B i).x A (h i)) (delta g fun i => (B i).y A (h i)) n := by
  unfold corr total
  refine tsum_congr fun z => ?_
  simp only [weight, delta, map_add, map_mul]
  ring

def Short (f : ℝ → ℂ) (r : ℝ) : Prop :=
  1 ≤ r ∧ (∀ x, ‖f x‖ ≤ r) ∧ ∀ x, f x ≠ 0 → |x| ≤ r

def Tame (L : Scale) (f : Window) : Prop :=
  ∃ r : ℕ → ℝ, L.Upper r 0 ∧ ∀ᶠ n in L.F, Short (f n) (r n)

variable {L : Scale} {f g : Window} {B : ℕ → Frame} {A : Angle} {m : ℝ}

theorem Scale.choose_ev {α : Type} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in L.F, ∃ y, P n y) : ∃ y : ℕ → α, ∀ᶠ n in L.F, P n (y n) := by
  classical
  refine ⟨fun n => if he : ∃ y, P n y then he.choose else Classical.arbitrary α, ?_⟩
  filter_upwards [h] with n hn
  simp only [dite_eq_left hn]
  exact hn.choose_spec

theorem Scale.Upper.product {u v : ℕ → ℝ} (hu : L.Upper u 0) (hv : L.Upper v 0)
    (h : ∀ᶠ n in L.F, 0 ≤ u n) (k : ∀ᶠ n in L.F, 0 ≤ v n) :
    L.Upper (fun n => u n * v n) 0 := by simpa using hu.mul hv h k

theorem Tame.delta (hf : Tame L f) (h : ℕ → ℝ) : Tame L (SubWeyl.delta f h) := by
  obtain ⟨r, hr, hfr⟩ := hf
  have hp : ∀ᶠ n in L.F, 0 ≤ r n := hfr.mono fun n e => zero_le_one.trans e.1
  refine ⟨_,hr.product hr hp hp,?_⟩
  filter_upwards [hfr] with n hn
  obtain ⟨hr₁,hr₂,hr₃⟩ := hn
  refine ⟨one_le_mul_of_one_le_of_one_le hr₁ hr₁, ?_, ?_⟩
  · intro x
    simp only [SubWeyl.delta, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hr₂ _) (hr₂ _) (norm_nonneg _) (zero_le_one.trans hr₁)
  · intro x hne
    have hx : f n x ≠ 0 := fun h₀ => hne (by simp [SubWeyl.delta,h₀])
    exact (hr₃ _ hx).trans (le_mul_of_one_le_right (zero_le_one.trans hr₁) hr₁)

theorem weight_box {B : Frame} {f g : ℝ → ℂ} {r s : ℝ} (hf : Short f r)
    (hg : Short g s) {z : Points} (hz : weight A B f g z ≠ 0) :
    z ∈ B.box A r s := by
  exact ⟨hf.2.2 _ (left_ne_zero_of_mul hz), hg.2.2 _ (right_ne_zero_of_mul hz)⟩

theorem weight_norm {B : Frame} {f g : ℝ → ℂ} {r s : ℝ} (hf : Short f r)
    (hg : Short g s) (z : Points) : ‖weight A B f g z‖ ≤ r*s := by
  rw [weight,norm_mul]
  exact mul_le_mul (hf.2.1 _) (hg.2.1 _) (norm_nonneg _) (zero_le_one.trans hf.1)

theorem count_scale {r s : ℕ → ℝ} (hb : L.Size (volume B) m)
    (hr : L.Upper r 0) (hs : L.Upper s 0) (hpr : ∀ᶠ n in L.F, 0 ≤ r n)
    (hps : ∀ᶠ n in L.F, 0 ≤ s n) :
    L.Upper (fun n => 4*r n*s n*(B n).vol + 2) (max m 0) := by
  have hp : ∀ᶠ n in L.F, 0 ≤ 4*r n*s n := by
    filter_upwards [hpr,hps] with n hn kn using by positivity
  have hq := (hr.const_mul 4 (by norm_num)).product hs
    (hpr.mono fun n e => mul_nonneg (by norm_num) e) hps
  have h := hq.mul hb.upper hp (hb.pos.mono fun n e => e.le)
  rw [zero_add] at h
  exact (h.weaken (le_max_left _ _)).add ((L.upper_const 2).weaken (le_max_right _ _))

theorem trivial_bound (A : Angle) (hb : L.Size (volume B) m)
    (hf : Tame L f) (hg : Tame L g) :
    L.Upper (fun n => ‖total A B f g n‖) (max m 0) := by
  obtain ⟨r,hr,hfr⟩ := hf
  obtain ⟨s,hs,hgs⟩ := hg
  have hp : ∀ᶠ n in L.F, 0 ≤ r n := hfr.mono fun n e => zero_le_one.trans e.1
  have hq : ∀ᶠ n in L.F, 0 ≤ s n := hgs.mono fun n e => zero_le_one.trans e.1
  have ht := count_scale hb hr hs hp hq
  have hu := ht.mul (hr.product hs hp hq) (by
    filter_upwards [hp,hq] with n hn kn
    have := (B n).nonneg
    positivity) (by filter_upwards [hp,hq] with n hn kn using mul_nonneg hn kn)
  rw [add_zero] at hu
  apply hu.mono
  filter_upwards [hb.pos,hfr,hgs,hp,hq] with n hn fn gn rn sn
  let S := (Frame.finite A hn (r n) (s n)).toFinset
  have he : ∀ z ∉ S, weight A (B n) (f n) (g n) z = 0 := fun z hz =>
    Classical.byContradiction fun h => hz (by simpa [S] using (weight_box fn gn h))
  have hc := Frame.count hn rn sn (U := S) (A := A)
    fun z hz => by simpa [S] using hz
  rw [total, tsum_eq_sum he]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun z _ => weight_norm fn gn z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg rn sn)

end TruthMines.Results.SubWeyl
