module

public import TruthMines.Results.DiagonalRamsey.TwinProjection
public import TruthMines.Results.ThreeColorDiagonalRamsey.Simplex
public import TruthMines.Results.ThreeColorDiagonalRamsey.TripleResponse

/-!
# Clique descent with three simultaneous weighted common neighbourhoods

For a subset `X ⊆ S` with lower color-degree thresholds `(r₀, r₁, r₂)` into `S`,
we maintain three simultaneous weighted column sets `Y₀, Y₁, Y₂` initialized at `S`.
At a maximizer of `∏_c δ_c^H * ∑_{i ∈ X} ∏_c A_c.part H i`, each layer inherits the
single-layer centering, spread, and threshold-sensitivity bounds from
`TruthMines.Results.DiagonalRamsey.Twin`, and `triple_tests_impossible` rules out failure
whenever `TriplePrices` holds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.ThreeColorDiagonalRamsey

open Finset Real Filter Topology
open scoped Classical
open TruthMines.Results.DiagonalRamsey
open TruthMines.Results.DiagonalRamsey.Twin

section Core
variable {ι : Type} {h₀ h₁ h₂ D : ℝ} {H : ℕ} {X S : Finset ι}
  {A : Layer ι h₀} {B : Layer ι h₁} {C : Layer ι h₂}

def value3 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂) : ℝ :=
  ∑ i ∈ X, A.part H i * B.part H i * C.part H i

def rows3 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂) (i : ι) : ℝ :=
  A.part H i * B.part H i * C.part H i / value3 H X A B C

theorem value3_rot1 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂) :
    value3 H X A B C = value3 H X B C A :=
  sum_congr rfl fun _ _ ↦ by ring

theorem value3_rot2 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂) :
    value3 H X A B C = value3 H X C A B :=
  sum_congr rfl fun _ _ ↦ by ring

theorem rows3_rot1 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂) :
    rows3 H X A B C = rows3 H X B C A := by
  ext i; unfold rows3; rw [value3_rot1]; ring

theorem rows3_rot2 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂) :
    rows3 H X A B C = rows3 H X C A B := by
  ext i; unfold rows3; rw [value3_rot2]; ring

/-- Homogeneous three-layer joint upper bound over all nonnegative column weights. -/
def Joint3 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂)
    (D : ℝ) : Prop :=
  ∀ α β γ : ι → ℝ, (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ β i) → (∀ i, 0 ≤ γ i) →
    value3 H X (A.weight α) (B.weight β) (C.weight γ) ≤
      D * A.norm H α * B.norm H β * C.norm H γ

theorem Joint3.rot1 (hj : Joint3 H X A B C D) : Joint3 H X B C A D := by
  intro β γ α hb hc ha
  rw [← value3_rot1]
  refine (hj α β γ ha hb hc).trans_eq ?_
  ring

theorem Joint3.rot2 (hj : Joint3 H X A B C D) : Joint3 H X C A B D :=
  hj.rot1.rot1

theorem Joint3.mono {E : ℝ} (hj : Joint3 H X A B C D) (he : D ≤ E) : Joint3 H X A B C E := by
  intro α β γ ha hb hc
  exact (hj α β γ ha hb hc).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (A.norm_nn H ha)) (B.norm_nn H hb))
      (C.norm_nn H hc))

/-- Maximizing triple of column probability measures with strictly positive joint score. -/
structure Winner3 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂) : Prop where
  power : 0 < H
  pos0 : 0 < h₀
  pos1 : 0 < h₁
  pos2 : 0 < h₂
  unitA : A.ν ∈ simplex A.Y
  unitB : B.ν ∈ simplex B.Y
  unitC : C.ν ∈ simplex C.Y
  pos : 0 < value3 H X A B C
  max : Joint3 H X A B C (value3 H X A B C)

theorem failed_joint3 [Fintype ι] (hH : 0 < H) (ha : 0 < h₀) (hb : 0 < h₁) (hc : 0 < h₂)
    (hd : 0 ≤ D) (hf : ¬ Joint3 H X A B C D) :
    A.Y.Nonempty ∧ B.Y.Nonempty ∧ C.Y.Nonempty ∧
    ∃ α β γ, Winner3 H X (A.weight α) (B.weight β) (C.weight γ) ∧
      D < value3 H X (A.weight α) (B.weight β) (C.weight γ) := by
  have hn : ∀ u v w : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ w i) →
      0 ≤ D * A.norm H u * B.norm H v * C.norm H w :=
    fun _ _ _ hu hv hw ↦ mul_nonneg (mul_nonneg (mul_nonneg hd (A.norm_nn H hu)) (B.norm_nn H hv))
      (C.norm_nn H hw)
  have hyA : A.Y.Nonempty := by
    by_contra! he; apply hf; intro u v w hu hv hw
    refine le_trans (le_of_eq ?_) (hn u v w hu hv hw)
    exact sum_eq_zero fun i _ ↦ by rw [(A.weight u).empty_part hH he, zero_mul, zero_mul]
  have hyB : B.Y.Nonempty := by
    by_contra! he; apply hf; intro u v w hu hv hw
    refine le_trans (le_of_eq ?_) (hn u v w hu hv hw)
    exact sum_eq_zero fun i _ ↦ by rw [(B.weight v).empty_part hH he, mul_zero, zero_mul]
  have hyC : C.Y.Nonempty := by
    by_contra! he; apply hf; intro u v w hu hv hw
    refine le_trans (le_of_eq ?_) (hn u v w hu hv hw)
    exact sum_eq_zero fun i _ ↦ by rw [(C.weight w).empty_part hH he, mul_zero]
  have hcont : Continuous (fun t : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      value3 H X (A.weight t.1) (B.weight t.2.1) (C.weight t.2.2)) := by
    simp only [value3, Layer.part, Layer.base, Layer.raw, Layer.weight, Pi.one_apply, mul_one]
    fun_prop (disch := first | exact Or.inr ha.le | exact Or.inr hb.le | exact Or.inr hc.le)
  obtain ⟨⟨α, β, γ⟩, ⟨hα, hβ, hγ⟩, ht⟩ :=
    ((simplex_compact A.Y).prod ((simplex_compact B.Y).prod (simplex_compact C.Y))).exists_isMaxOn
      ((simplex_nonempty hyA).prod ((simplex_nonempty hyB).prod (simplex_nonempty hyC)))
      hcont.continuousOn
  have hm : Joint3 H X A B C (value3 H X (A.weight α) (B.weight β) (C.weight γ)) := by
    intro u v w hu hv hw
    obtain ⟨f, h₁, e₁⟩ := normalize hyA hu
    obtain ⟨g, h₂, e₂⟩ := normalize hyB hv
    obtain ⟨k, h₃, e₃⟩ := normalize hyC hw
    have he : value3 H X (A.weight f) (B.weight g) (C.weight k) ≤
        value3 H X (A.weight α) (B.weight β) (C.weight γ) :=
      ht (a := (f, g, k)) ⟨h₁, h₂, h₃⟩
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right he (A.norm_nn H hu)) (B.norm_nn H hv))
        (C.norm_nn H hw))
    simp only [value3, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [A.hom H i hu h₁ e₁, B.hom H i hv h₂ e₂, C.hom H i hw h₃ e₃]
    ring
  have hh : D < value3 H X (A.weight α) (B.weight β) (C.weight γ) :=
    lt_of_not_ge fun h ↦ hf (hm.mono h)
  exact ⟨hyA, hyB, hyC, α, β, γ, ⟨hH, ha, hb, hc, hα, hβ, hγ, hd.trans_lt hh, hm⟩, hh⟩

namespace Winner3

variable (o : Winner3 H X A B C)
include o

theorem rot1 : Winner3 H X B C A := by
  have he := value3_rot1 H X A B C
  exact ⟨o.power, o.pos1, o.pos2, o.pos0, o.unitB, o.unitC, o.unitA,
    he ▸ o.pos, he ▸ o.max.rot1⟩

theorem rot2 : Winner3 H X C A B := o.rot1.rot1

theorem nn (i : ι) : 0 ≤ A.ν i := o.unitA.1.1 i
theorem unit : ∑ i ∈ A.Y, A.ν i = 1 := o.unitA.2

theorem row_nn (i : ι) : 0 ≤ rows3 H X A B C i :=
  div_nonneg (mul_nonneg (mul_nonneg (A.part_nn ..) (B.part_nn ..)) (C.part_nn ..)) o.pos.le

theorem row_unit : ∑ i ∈ X, rows3 H X A B C i = 1 := by
  simp only [rows3, ← sum_div]
  exact div_self o.pos.ne'

theorem active {i : ι} (hi : 0 < rows3 H X A B C i) : 0 < A.base i := by
  have hh := (lt_div_iff₀ o.pos).mp hi
  rw [zero_mul] at hh
  have hab : 0 < A.part H i * B.part H i := pos_of_mul_pos_left hh (C.part_nn ..)
  exact A.base_pos o.power (pos_of_mul_pos_left hab (B.part_nn ..))

theorem perturb3 {T₀ T₁ T₂ : Finset ι} {f g k : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hk : ∀ i, 0 ≤ k i)
    (hf' : A.SupportedOn T₀ f) (hg' : B.SupportedOn T₁ g) (hk' : C.SupportedOn T₂ k)
    (hj : Joint3 H S (A.onSet T₀) (B.onSet T₁) (C.onSet T₂) (value3 H X A B C * D)) :
    ∑ i ∈ S, rows3 H X A B C i * (A.gain H i f * B.gain H i g * C.gain H i k) ≤
      D * A.cost f ^ H * B.cost g ^ H * C.cost k ^ H := by
  have hc := hj _ _ _ (A.test_nn o.nn hf) (B.test_nn o.rot1.nn hg) (C.test_nn o.rot2.nn hk)
  rw [A.test_norm o.pos0 hf', B.test_norm o.pos1 hg', C.test_norm o.pos2 hk'] at hc
  apply le_of_mul_le_mul_left _ o.pos
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_sum]
  refine le_trans ?_ hc
  refine sum_le_sum fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg (Layer.part_nn ..) (Layer.part_nn ..)) (Layer.part_nn ..)
  have hp1 : 0 < rows3 H X B C A i := by rw [← rows3_rot1]; exact hp
  have hp2 : 0 < rows3 H X C A B i := by rw [← rows3_rot2]; exact hp
  rw [← A.test_part o.pos0 o.nn hf hf' (o.active hp),
      ← B.test_part o.pos1 o.rot1.nn hg hg' (o.rot1.active hp1),
      ← C.test_part o.pos2 o.rot2.nn hk hk' (o.rot2.active hp2),
      rows3]
  have hne := o.pos.ne'
  exact le_of_eq (by field_simp [hne])

theorem solo3 {T₀ : Finset ι} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : A.SupportedOn T₀ f)
    (hj : Joint3 H X (A.onSet T₀) B C (value3 H X A B C * D)) :
    ∑ i ∈ X, rows3 H X A B C i * A.gain H i f ≤ D * A.cost f ^ H := by
  have he := o.perturb3 (S := X) (D := D) hf (g := 1) (k := 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hf' (B.all 1) (C.all 1) hj
  rw [B.cost_one o.rot1.unit, C.cost_one o.rot2.unit, one_pow, mul_one, mul_one] at he
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hp
  · simp [← hz]
  have hp1 : 0 < rows3 H X B C A i := by rw [← rows3_rot1]; exact hp
  have hp2 : 0 < rows3 H X C A B i := by rw [← rows3_rot2]; exact hp
  simp only [B.gain_one (o.rot1.active hp1), C.gain_one (o.rot2.active hp2), mul_one]

theorem maximal3 : A.Maximal H X (rows3 H X A B C) := by
  refine ⟨o.power, o.pos0, o.nn, o.unit, o.row_nn, o.row_unit, fun _ _ hp ↦ o.active hp, ?_⟩
  intro f hf
  simpa only [one_mul] using o.solo3 (D := 1) hf (A.all f) (by rw [mul_one]; exact o.max)

theorem below3 : A.d < 1 := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ X, rows3 H X A B C i) ≠ 0 by
    rw [o.row_unit]; norm_num)
  have he := o.active ((o.row_nn i).lt_of_ne (Ne.symm hi))
  exact (A.mass_gt o.maximal3.total he).trans_le (A.mass_le o.nn o.maximal3.total i)

theorem measure3 (i : ι) (hi : 0 < rows3 H X A B C i) (hd : 0 ≤ A.d) : 0 < A.mass i :=
  hd.trans_lt (A.mass_gt o.maximal3.total (o.active hi))

theorem spread3 {J a p θ η : ℝ} (ha : Ready H h₀ J a p θ) (he : 2 * a * J = η)
    (cut : ∀ T ⊂ A.Y, Joint3 H X (A.onSet T) B C
      (value3 H X A B C * ((T.card : ℝ) ^ η / (A.Y.card : ℝ) ^ η))) :
    Spread A.ν A.Y a := by
  refine o.maximal3.spread ha.hlt (η := η) (by rw [mul_assoc, ha.match_pow, he]) ?_
  intro T ht
  have hc : Joint3 H X (A.onSet T) B C
      (value3 H X A B C * ((T.card : ℝ) ^ η / (A.Y.card : ℝ) ^ η)) := by
    rcases eq_or_ssubset_of_subset ht with h | h
    · subst T
      have hy : 0 < (A.Y.card : ℝ) := by
        obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
          rw [o.unit]; norm_num)
        exact_mod_cast card_pos.mpr ⟨i, hi⟩
      rw [div_self (Real.rpow_pos_of_pos hy η).ne', mul_one]
      exact o.max
    · exact cut T h
  have hy : 0 < (A.Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
      rw [o.unit]; norm_num)
    exact_mod_cast card_pos.mpr ⟨i, hi⟩
  have hc' := o.solo3 (Layer.cut_nn T) (A.restrict ht) hc
  refine (mul_le_mul_of_nonneg_left hc' (Real.rpow_nonneg (by positivity) η)).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy η).ne']

end Winner3

theorem singleton_joint3 (ha : 0 ≤ A.d) (hb : 0 ≤ B.d) (hc : 0 ≤ C.d)
    (hh0 : 0 < h₀) (hh0' : h₀ ≤ 1) (hh1 : 0 < h₁) (hh1' : h₁ ≤ 1)
    (hh2 : 0 < h₂) (hh2' : h₂ ≤ 1) (v : ι) :
    Joint3 H {v} A B C
      ((A.Y.card : ℝ) ^ ((1 - h₀) * H) * (B.Y.card : ℝ) ^ ((1 - h₁) * H) *
       (C.Y.card : ℝ) ^ ((1 - h₂) * H)) := by
  intro u w k hu hw hk
  rw [value3, sum_singleton]
  have pA := A.part_bound ha hh0 hh0' H v hu
  have pB := B.part_bound hb hh1 hh1' H v hw
  have pC := C.part_bound hc hh2 hh2' H v hk
  have pAB := mul_le_mul pA pB ((B.weight w).part_nn ..)
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (A.norm_nn H hu))
  exact (mul_le_mul pAB pC ((C.weight k).part_nn ..)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (A.norm_nn H hu))
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (B.norm_nn H hw)))).trans_eq (by ring)

/-! ## Three-layer threshold locking -/

def Sweep3 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂)
    (D : ℝ) : Prop :=
  ∀ δ₀ δ₁ δ₂ : ℝ, 0 < δ₀ → 0 < δ₁ → 0 < δ₂ → δ₀ ≤ 1 → δ₁ ≤ 1 → δ₂ ≤ 1 →
    Joint3 H X (A.shift δ₀) (B.shift δ₁) (C.shift δ₂) (D / (δ₀ * δ₁ * δ₂) ^ H)

def Locked3 (H : ℕ) (X : Finset ι) (A : Layer ι h₀) (B : Layer ι h₁) (C : Layer ι h₂)
    (δ : ℝ) : Prop :=
  ∀ t : ℝ, -0.125 ≤ t → t ≤ 0.125 →
    (1 + t) ^ H * value3 H X (A.shift (t * δ)) B C ≤ value3 H X A B C

private lemma locked3_of_max {δ₀ δ₁ δ₂ : ℝ} (hd : 0.16 ≤ A.d)
    (h0 : 0 < δ₀) (h1 : 0 < δ₁) (h2 : 0 < δ₂)
    (o : Winner3 H X (A.shift δ₀) B C)
    (hm : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      (a * δ₁ * δ₂) ^ H * value3 H X (A.shift a) B C ≤
      (δ₀ * δ₁ * δ₂) ^ H * value3 H X (A.shift δ₀) B C) :
    Locked3 H X (A.shift δ₀) B C δ₀ := by
  intro t ht ht'
  have hu : A.d + δ₀ < 1 := o.below3
  have ha : (1 + t) * δ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg (by linarith) h0.le, by nlinarith⟩
  have he : (A.shift δ₀).shift (t * δ₀) = A.shift ((1 + t) * δ₀) := by
    simp only [Layer.shift, add_mul, one_mul, add_assoc]
  have hc := hm _ ha
  have hrew : (((1 + t) * δ₀) * δ₁ * δ₂) ^ H = (δ₀ * δ₁ * δ₂) ^ H * (1 + t) ^ H := by
    rw [← mul_pow]; congr 1; ring
  rw [hrew, mul_assoc] at hc
  rw [he]
  exact le_of_mul_le_mul_left hc (by positivity)

theorem failed_sweep3 [Fintype ι] (hH : 0 < H) (ha : 0 < h₀) (hb : 0 < h₁) (hc : 0 < h₂)
    (hd : 0 ≤ D) (hp0 : 0.16 ≤ A.d) (hp1 : 0.16 ≤ B.d) (hp2 : 0.16 ≤ C.d)
    (hf : ¬ Sweep3 H X A B C D) :
    A.Y.Nonempty ∧ B.Y.Nonempty ∧ C.Y.Nonempty ∧
    ∃ (δ₀ δ₁ δ₂ : ℝ) (α β γ : ι → ℝ),
      0 < δ₀ ∧ 0 < δ₁ ∧ 0 < δ₂ ∧ δ₀ ≤ 1 ∧ δ₁ ≤ 1 ∧ δ₂ ≤ 1 ∧
      Winner3 H X ((A.shift δ₀).weight α) ((B.shift δ₁).weight β) ((C.shift δ₂).weight γ) ∧
      Locked3 H X ((A.shift δ₀).weight α) ((B.shift δ₁).weight β) ((C.shift δ₂).weight γ) δ₀ ∧
      Locked3 H X ((B.shift δ₁).weight β) ((C.shift δ₂).weight γ) ((A.shift δ₀).weight α) δ₁ ∧
      Locked3 H X ((C.shift δ₂).weight γ) ((A.shift δ₀).weight α) ((B.shift δ₁).weight β) δ₂ ∧
      D / (δ₀ * δ₁ * δ₂) ^ H <
        value3 H X ((A.shift δ₀).weight α) ((B.shift δ₁).weight β) ((C.shift δ₂).weight γ) := by
  unfold Sweep3 at hf
  push Not at hf
  obtain ⟨e0, e1, e2, he0, he1, he2, he0', he1', he2', hbad⟩ := hf
  obtain ⟨hyA, hyB, hyC, u, v, w, w0, h₀⟩ :=
    failed_joint3 hH ha hb hc (div_nonneg hd (by positivity)) hbad
  let F (t : (ℝ × ℝ × ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ)) :=
    (t.1.1 * t.1.2.1 * t.1.2.2) ^ H *
      value3 H X ((A.shift t.1.1).weight t.2.1) ((B.shift t.1.2.1).weight t.2.2.1)
        ((C.shift t.1.2.2).weight t.2.2.2)
  have hcont : Continuous F := by
    simp only [F, value3, Layer.part, Layer.base, Layer.raw, Layer.weight, Layer.shift,
      Pi.one_apply, mul_one]
    fun_prop (disch := first | exact Or.inr ha.le | exact Or.inr hb.le | exact Or.inr hc.le)
  let I := isCompact_Icc (a := (0 : ℝ)) (b := 1)
  have hs := (I.prod (I.prod I)).prod
    ((simplex_compact A.Y).prod ((simplex_compact B.Y).prod (simplex_compact C.Y)))
  obtain ⟨⟨⟨δ₀, δ₁, δ₂⟩, α, β, γ⟩, ⟨⟨hδ0, hδ1, hδ2⟩, hα, hβ, hγ⟩, hm⟩ :=
    hs.exists_isMaxOn
      ⟨((e0, e1, e2), u, v, w), ⟨⟨he0.le, he0'⟩, ⟨he1.le, he1'⟩, he2.le, he2'⟩,
        w0.unitA, w0.unitB, w0.unitC⟩
      hcont.continuousOn
  have h₁ : D < F ((e0, e1, e2), u, v, w) := by
    unfold F; dsimp; rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp h₀
  let A' := (A.shift δ₀).weight α
  let B' := (B.shift δ₁).weight β
  let C' := (C.shift δ₂).weight γ
  have h₂ : D < (δ₀ * δ₁ * δ₂) ^ H * value3 H X A' B' C' :=
    h₁.trans_le (hm (a := ((e0, e1, e2), u, v, w))
      ⟨⟨⟨he0.le, he0'⟩, ⟨he1.le, he1'⟩, he2.le, he2'⟩, w0.unitA, w0.unitB, w0.unitC⟩)
  have h0p : 0 < δ₀ := hδ0.1.lt_of_ne (by
    rintro rfl; simp [zero_pow hH.ne'] at h₂; exact hd.not_gt h₂)
  have h1p : 0 < δ₁ := hδ1.1.lt_of_ne (by
    rintro rfl; simp [zero_pow hH.ne'] at h₂; exact hd.not_gt h₂)
  have h2p : 0 < δ₂ := hδ2.1.lt_of_ne (by
    rintro rfl; simp [zero_pow hH.ne'] at h₂; exact hd.not_gt h₂)
  have hv : 0 < value3 H X A' B' C' := pos_of_mul_pos_right (hd.trans_lt h₂) (by positivity)
  have o : Winner3 H X A' B' C' := by
    refine ⟨hH, ha, hb, hc, hα, hβ, hγ, hv, ?_⟩
    by_contra hb'
    obtain ⟨_, _, _, u', v', w', o', hx⟩ := failed_joint3 hH ha hb hc hv.le hb'
    apply hx.not_ge
    apply le_of_mul_le_mul_left _ (show 0 < (δ₀ * δ₁ * δ₂) ^ H by positivity)
    exact hm (a := ((δ₀, δ₁, δ₂), u', v', w'))
      ⟨⟨hδ0, hδ1, hδ2⟩, o'.unitA, o'.unitB, o'.unitC⟩
  refine ⟨hyA, hyB, hyC, δ₀, δ₁, δ₂, α, β, γ, h0p, h1p, h2p, hδ0.2, hδ1.2, hδ2.2, o,
    ?_, ?_, ?_, ?_⟩
  · apply locked3_of_max (A := A.weight α) hp0 h0p h1p h2p o
    intro a ha'
    exact hm (a := ((a, δ₁, δ₂), α, β, γ)) ⟨⟨ha', hδ1, hδ2⟩, hα, hβ, hγ⟩
  · apply locked3_of_max (A := B.weight β) hp1 h1p h2p h0p o.rot1
    intro b hb'
    change (b * δ₂ * δ₀) ^ H * value3 H X ((B.weight β).shift b) C' A' ≤
      (δ₁ * δ₂ * δ₀) ^ H * value3 H X B' C' A'
    have h1' : value3 H X ((B.weight β).shift b) C' A' = value3 H X A' ((B.weight β).shift b) C' :=
      (value3_rot1 H X A' ((B.weight β).shift b) C').symm
    have h2' : value3 H X B' C' A' = value3 H X A' B' C' :=
      (value3_rot1 H X A' B' C').symm
    rw [h1', h2', show b * δ₂ * δ₀ = δ₀ * b * δ₂ by ring, show δ₁ * δ₂ * δ₀ = δ₀ * δ₁ * δ₂ by ring]
    exact hm (a := ((δ₀, b, δ₂), α, β, γ)) ⟨⟨hδ0, hb', hδ2⟩, hα, hβ, hγ⟩
  · apply locked3_of_max (A := C.weight γ) hp2 h2p h0p h1p o.rot2
    intro c hc'
    change (c * δ₀ * δ₁) ^ H * value3 H X ((C.weight γ).shift c) A' B' ≤
      (δ₂ * δ₀ * δ₁) ^ H * value3 H X C' A' B'
    have h1' : value3 H X ((C.weight γ).shift c) A' B' = value3 H X A' B' ((C.weight γ).shift c) :=
      (value3_rot2 H X A' B' ((C.weight γ).shift c)).symm
    have h2' : value3 H X C' A' B' = value3 H X A' B' C' :=
      (value3_rot2 H X A' B' C').symm
    rw [h1', h2', show c * δ₀ * δ₁ = δ₀ * δ₁ * c by ring, show δ₂ * δ₀ * δ₁ = δ₀ * δ₁ * δ₂ by ring]
    exact hm (a := ((δ₀, δ₁, c), α, β, γ)) ⟨⟨hδ0, hδ1, hc'⟩, hα, hβ, hγ⟩
  · rw [div_lt_iff₀ (by positivity), mul_comm]; exact h₂

private lemma change_id3 (A : Layer ι h₀) {δ t : ℝ} (ht : -0.125 ≤ t)
    {i : ι} (hi : 0 < A.base i) :
    A.part H i * change H t (A.sensitivity δ i) =
      (1 + t) ^ H * (A.shift (t * δ)).part H i := by
  have he : (A.shift (t * δ)).base i = A.base i - t * δ * A.total := by
    simp only [Layer.base, Layer.raw, Layer.shift, Layer.total, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by simp only [Pi.one_apply]; ring
  have h : 0 ≤ 1 + t := by linarith
  rw [Layer.part, Layer.part, change, Layer.sensitivity, he, max_eq_left hi.le,
    ← mul_pow, ← mul_pow, mul_max_of_nonneg _ _ hi.le, mul_max_of_nonneg _ _ h,
    mul_zero, mul_zero]
  congr 2
  field_simp

theorem Locked3.test3 {δ : ℝ} (o : Winner3 H X A B C) (hl : Locked3 H X A B C δ)
    {t : ℝ} (ht : -0.125 ≤ t) (ht' : t ≤ 0.125) :
    ∑ i ∈ X, rows3 H X A B C i * change H t (A.sensitivity δ i) ≤ 1 := by
  apply le_of_mul_le_mul_left _ o.pos
  rw [mul_one]
  refine le_trans ?_ (hl t ht ht')
  rw [mul_sum]
  conv_rhs => rw [value3, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with he | hi
  · rw [← he, zero_mul, mul_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _)
      (mul_nonneg (mul_nonneg (Layer.part_nn ..) (Layer.part_nn ..)) (Layer.part_nn ..))
  have hid := change_id3 (H := H) (δ := δ) A ht (o.active hi)
  have hne := o.pos.ne'
  rw [rows3]
  exact le_of_eq (calc
    value3 H X A B C * (A.part H i * B.part H i * C.part H i / value3 H X A B C *
        change H t (A.sensitivity δ i))
      = (A.part H i * change H t (A.sensitivity δ i)) * (B.part H i * C.part H i) := by
        field_simp [hne]
    _ = (1 + t) ^ H * ((A.shift (t * δ)).part H i * B.part H i * C.part H i) := by
        rw [hid]; ring)

theorem Locked3.small3 {δ : ℝ} (o : Winner3 H X A B C) (hl : Locked3 H X A B C δ)
    (hc : ∑ i ∈ X, rows3 H X A B C i * |A.diff H i| ≤ 4e-18) :
    ∑ i ∈ X, rows3 H X A B C i * |A.error H δ i| ≤ 5e-18 := by
  have hp := hl.test3 o (t := 1e-10) (by norm_num) (by norm_num)
  have hn := hl.test3 o (t := -1e-10) (by norm_num) (by norm_num)
  have heq : ∑ i ∈ X, rows3 H X A B C i * |A.error H δ i| =
      (∑ i ∈ X, rows3 H X A B C i * |A.diff H i|) +
      1e-19 * (∑ i ∈ X, rows3 H X A B C i * change H 1e-10 (A.sensitivity δ i)) +
      1e-19 * (∑ i ∈ X, rows3 H X A B C i * change H (-1e-10) (A.sensitivity δ i)) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (A.error_nn H δ i), Layer.error]
    ring
  linarith only [heq, hc, hp, hn]

/-! ## Three-move price certificate and pivot contradiction -/

structure TriplePrices (P : TripleProfile) (θ L p₀ p₁ p₂ J u : ℝ) : Prop where
  valid : P.Valid
  theta_eq : (P.z : ℝ) = θ
  gap : L + 0.00003 ≤ P.C
  moves : tripleMoveSum u J θ p₀ p₁ p₂ ≤ L
  pos0 : exp (full p₀ J) ≤ 100000
  pos1 : exp (full p₁ J) ≤ 100000
  pos2 : exp (full p₂ J) ≤ 100000
  negSingle : exp (J * log 1.19 + 0.000001) ≤ 100000
  negAll : exp (3 * (J * log 1.19 + 0.000001)) ≤ 100000

namespace Winner3

variable (o : Winner3 H X A B C)
include o

theorem test3 {J a₀ a₁ a₂ p₀ p₁ p₂ θ x y z : ℝ} {T₀ T₁ T₂ : Finset ι} {v : ι}
    (rA : Ready H h₀ J a₀ p₀ θ) (rB : Ready H h₁ J a₁ p₁ θ) (rC : Ready H h₂ J a₂ p₂ θ)
    (gA : A.Good H p₀ v) (gB : B.Good H p₁ v) (gC : C.Good H p₂ v)
    (hx : -0.19 ≤ x) (hx' : x ≤ 1) (hy : -0.19 ≤ y) (hy' : y ≤ 1)
    (hz : -0.19 ≤ z) (hz' : z ≤ 1)
    (hf : A.SupportedOn T₀ (A.tilt v x))
    (hg : B.SupportedOn T₁ (B.tilt v y))
    (hk : C.SupportedOn T₂ (C.tilt v z))
    (hj : Joint3 H S (A.onSet T₀) (B.onSet T₁) (C.onSet T₂) (value3 H X A B C * D)) :
    ∑ i ∈ S, rows3 H X A B C i *
        allThree H (x * A.corr H v i) (y * B.corr H v i) (z * C.corr H v i) ≤
      D * A.cost (A.tilt v x) ^ H * B.cost (B.tilt v y) ^ H * C.cost (C.tilt v z) ^ H := by
  refine le_trans (le_of_eq ?_)
    (o.perturb3 (gA.nonnegative rA hx hx') (gB.nonnegative rB hy hy') (gC.nonnegative rC hz hz')
      hf hg hk hj)
  refine sum_congr rfl fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz0 | hi
  · simp [← hz0]
  have hi1 : 0 < rows3 H X B C A i := by rw [← rows3_rot1]; exact hi
  have hi2 : 0 < rows3 H X C A B i := by rw [← rows3_rot2]; exact hi
  rw [A.gain_tilt o.maximal3.total rA.pos (gA.mpos rA)
        (o.measure3 i hi (rA.ppos.le.trans gA.base)) (o.active hi),
      B.gain_tilt o.rot1.maximal3.total rB.pos (gB.mpos rB)
        (o.rot1.measure3 i hi1 (rB.ppos.le.trans gB.base)) (o.rot1.active hi1),
      C.gain_tilt o.rot2.maximal3.total rC.pos (gC.mpos rC)
        (o.rot2.measure3 i hi2 (rC.ppos.le.trans gC.base)) (o.rot2.active hi2)]
  rfl

theorem main_test3 {J a₀ a₁ a₂ p₀ p₁ p₂ θ u : ℝ} {T₀ : Finset ι} {v : ι}
    (rA : Ready H h₀ J a₀ p₀ θ) (rB : Ready H h₁ J a₁ p₁ θ) (rC : Ready H h₂ J a₂ p₂ θ)
    (gA : A.Good H p₀ v) (gB : B.Good H p₁ v) (gC : C.Good H p₂ v) (hd : 0 ≤ D)
    (ht : A.SupportedOn T₀ (A.tilt v 1))
    (hj : Joint3 H S (A.onSet T₀) B C (value3 H X A B C * (D * exp (-u)))) :
    ∑ i ∈ S, rows3 H X A B C i *
        allThree H (A.corr H v i) (θ * B.corr H v i) (θ * C.corr H v i) ≤
      D * tripleMoveTerm u J θ p₀ p₁ p₂ := by
  have hθ0 : -0.19 ≤ θ := by linarith [rB.positive]
  have hθ1 : θ ≤ 1 := rB.lt_one.le
  have he := o.test3 rA rB rC gA gB gC (by norm_num) le_rfl hθ0 hθ1 hθ0 hθ1
    ht (B.all _) (C.all _) hj
  simp only [one_mul] at he
  refine he.trans ?_
  unfold tripleMoveTerm
  rw [exp_add, exp_add, exp_add]
  have cA := gA.cost_full rA
  have cB := gB.cost_partial rB
  have cC := gC.cost_partial rC
  have nnB := pow_nonneg (B.cost_nn o.rot1.nn (gB.nonnegative rB hθ0 hθ1)) H
  have nnC := pow_nonneg (C.cost_nn o.rot2.nn (gC.nonnegative rC hθ0 hθ1)) H
  have m1 := mul_le_mul_of_nonneg_left cA (mul_nonneg hd (exp_pos (-u)).le)
  have m2 := mul_le_mul m1 cB nnB (by positivity)
  have m3 := mul_le_mul m2 cC nnC (by positivity)
  refine m3.trans_eq ?_
  ring

theorem move3 {J a₀ a₁ a₂ p₀ p₁ p₂ θ u : ℝ} {v : ι}
    (rA : Ready H h₀ J a₀ p₀ θ) (rB : Ready H h₁ J a₁ p₁ θ) (rC : Ready H h₂ J a₂ p₂ θ)
    (gA : A.Good H p₀ v) (gB : B.Good H p₁ v) (gC : C.Good H p₂ v) (hS : S ⊆ X)
    (hj : Joint3 H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B C (value3 H X A B C * exp (-u))) :
    ∑ i ∈ nb A.G S v, rows3 H X A B C i *
        allThree H (A.corr H v i) (θ * B.corr H v i) (θ * C.corr H v i) ≤
      tripleMoveTerm u J θ p₀ p₁ p₂ := by
  have he := o.main_test3 (S := nb A.G X v) (D := 1) (u := u) rA rB rC gA gB gC zero_le_one
    (A.restrict_nb v) (by rw [one_mul]; exact hj)
  rw [one_mul] at he
  refine le_trans (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (allThree_nn ..)) ?_) he
  intro i hi
  exact mem_nb.mpr ⟨hS (mem_nb.mp hi).1, (mem_nb.mp hi).2⟩

theorem single_unrestricted3 {J a₀ p₀ θ x r : ℝ} {v : ι}
    (rA : Ready H h₀ J a₀ p₀ θ) (gA : A.Good H p₀ v)
    (hx : -0.19 ≤ x) (hx' : x ≤ 1)
    (hr : A.cost (A.tilt v x) ^ H ≤ exp r) (hS : S ⊆ X) :
    ∑ i ∈ S, rows3 H X A B C i * response H (x * A.corr H v i) ≤ exp r := by
  have hc := o.solo3 (D := 1) (gA.nonnegative rA hx hx') (A.all _) (by rw [mul_one]; exact o.max)
  rw [one_mul] at hc
  have hgain : ∑ i ∈ X, rows3 H X A B C i * response H (x * A.corr H v i) =
      ∑ i ∈ X, rows3 H X A B C i * A.gain H i (A.tilt v x) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rcases (o.row_nn i).eq_or_lt with hz | hi
    · simp [← hz]
    rw [A.gain_tilt o.maximal3.total rA.pos (gA.mpos rA)
      (o.measure3 i hi (rA.ppos.le.trans gA.base)) (o.active hi)]
  refine (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (response_nn ..)) hS).trans ?_
  rw [hgain]
  exact hc.trans hr

theorem defeats3 {P : TripleProfile} {θ L p₀ p₁ p₂ J a₀ a₁ a₂ u δ₀ δ₁ δ₂ : ℝ}
    (rA : Ready H h₀ J a₀ p₀ θ) (rB : Ready H h₁ J a₁ p₁ θ) (rC : Ready H h₂ J a₂ p₂ θ)
    (hpA : p₀ ≤ A.d) (hpB : p₁ ≤ B.d) (hpC : p₂ ≤ C.d)
    (hδ0 : 0 < δ₀) (hδ1 : 0 < δ₁) (hδ2 : 0 < δ₂)
    (lA : Locked3 H X A B C δ₀) (lB : Locked3 H X B C A δ₁) (lC : Locked3 H X C A B δ₂)
    (hp : TriplePrices P θ L p₀ p₁ p₂ J u)
    (hpart : ∀ v ∈ X, ∀ i ∈ X, v ≠ i →
      (A.G.Adj v i ∧ ¬ B.G.Adj v i ∧ ¬ C.G.Adj v i) ∨
      (¬ A.G.Adj v i ∧ B.G.Adj v i ∧ ¬ C.G.Adj v i) ∨
      (¬ A.G.Adj v i ∧ ¬ B.G.Adj v i ∧ C.G.Adj v i))
    (sA : Spread A.ν A.Y a₀) (sB : Spread B.ν B.Y a₁) (sC : Spread C.ν C.Y a₂)
    (hatom : (A.Y.card : ℝ) ^ ((1 - h₀) * H) * (B.Y.card : ℝ) ^ ((1 - h₁) * H) *
        (C.Y.card : ℝ) ^ ((1 - h₂) * H) ≤
      value3 H X A B C * (0.00001 * exp (-u)))
    (stepA : ∀ v ∈ X, Joint3 H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B C
      (value3 H X A B C * exp (-u)))
    (stepB : ∀ v ∈ X, Joint3 H (nb B.G X v) A (B.onSet (nb B.G B.Y v)) C
      (value3 H X A B C * exp (-u)))
    (stepC : ∀ v ∈ X, Joint3 H (nb C.G X v) A B (C.onSet (nb C.G C.Y v))
      (value3 H X A B C * exp (-u))) :
    False := by
  have hh : 2 ≤ (H : ℝ) := by linarith [rA.large]
  have hdA := rA.ppos.le.trans hpA
  have hdB := rB.ppos.le.trans hpB
  have hdC := rC.ppos.le.trans hpC
  have eA := lA.small3 o (o.maximal3.center hdA hh (rA.corrected sA o.nn o.unit))
  have eB := lB.small3 o.rot1 (o.rot1.maximal3.center hdB hh (rB.corrected sB o.rot1.nn o.rot1.unit))
  have eC := lC.small3 o.rot2 (o.rot2.maximal3.center hdC hh (rC.corrected sC o.rot2.nn o.rot2.unit))
  rw [← rows3_rot1 H X A B C] at eB
  rw [← rows3_rot2 H X A B C] at eC
  obtain ⟨S, hSX, hm, hs⟩ := good_subset3 o.row_nn o.row_unit eA eB eC
  have hv1 (i : ι) (hi : i ∈ S) : 0 < rows3 H X B C A i := by
    rw [← rows3_rot1]; exact (hs i hi).1
  have hv2 (i : ι) (hi : i ∈ S) : 0 < rows3 H X C A B i := by
    rw [← rows3_rot2]; exact (hs i hi).1
  have regA (i : ι) (hi : i ∈ S) :=
    A.regular rA.large o.maximal3.total hdA hδ0 (o.active (hs i hi).1) (hs i hi).2.1
  have regB (i : ι) (hi : i ∈ S) :=
    B.regular rB.large o.rot1.maximal3.total hdB hδ1 (o.rot1.active (hv1 i hi)) (hs i hi).2.2.1
  have regC (i : ι) (hi : i ∈ S) :=
    C.regular rC.large o.rot2.maximal3.total hdC hδ2 (o.rot2.active (hv2 i hi)) (hs i hi).2.2.2
  refine triple_tests_impossible hp.valid hp.theta_eq hp.gap
    (fun v hv i hi ↦ hpart v (hSX hv) i (hSX hi))
    rA.large (A.kernel o.nn H S) (B.kernel o.rot1.nn H S) (C.kernel o.rot2.nn H S)
    o.row_nn (fun i hi ↦ (hs i hi).1) hm
    (Layer.reference_pos hdA hδ0) (Layer.reference_pos hdB hδ1) (Layer.reference_pos hdC hδ2)
    (fun i hi ↦ (regA i hi).2) (fun i hi ↦ (regB i hi).2) (fun i hi ↦ (regC i hi).2) ?_
  intro v hv
  have gA : A.Good H p₀ v :=
    ⟨o.nn, o.unit, hpA.trans (A.mass_gt o.maximal3.total (o.active (hs v hv).1)).le, hpA,
      (regA v hv).1⟩
  have gB : B.Good H p₁ v :=
    ⟨o.rot1.nn, o.rot1.unit, hpB.trans (B.mass_gt o.rot1.maximal3.total
      (o.rot1.active (hv1 v hv))).le, hpB, (regB v hv).1⟩
  have gC : C.Good H p₂ v :=
    ⟨o.rot2.nn, o.rot2.unit, hpC.trans (C.mass_gt o.rot2.maximal3.total
      (o.rot2.active (hv2 v hv))).le, hpC, (regC v hv).1⟩
  change TripleTests θ L A.G B.G C.G H S (rows3 H X A B C) v (A.corr H v) (B.corr H v) (C.corr H v)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have m0 := o.move3 rA rB rC gA gB gC hSX (stepA v (hSX hv))
    have m1 := o.rot1.move3 rB rC rA gB gC gA hSX
      (by rw [← value3_rot1 H X A B C]; exact (stepB v (hSX hv)).rot1)
    have m2 := o.rot2.move3 rC rA rB gC gA gB hSX
      (by rw [← value3_rot2 H X A B C]; exact (stepC v (hSX hv)).rot2)
    rw [← rows3_rot1 H X A B C] at m1
    rw [← rows3_rot2 H X A B C] at m2
    have hmoves := hp.moves
    unfold tripleMoveSum at hmoves
    exact (add_le_add (add_le_add m0 m1) m2).trans hmoves
  · have hj := (singleton_joint3 (H := H) hdA hdB hdC
      rA.hpos rA.hlt.le rB.hpos rB.hlt.le rC.hpos rC.hlt.le v).mono hatom
    have hu := o.rot2.main_test3 (S := {v}) (D := 0.00001) (u := u) rC rA rB gC gA gB
      (by norm_num) (C.all _) (by rw [← value3_rot2 H X A B C]; exact hj.rot2)
    rw [sum_singleton, ← rows3_rot2 H X A B C] at hu
    refine hu.trans ?_
    have hm0 : 0 ≤ tripleMoveTerm u J θ p₀ p₁ p₂ := by unfold tripleMoveTerm; positivity
    have hm1 : 0 ≤ tripleMoveTerm u J θ p₁ p₂ p₀ := by unfold tripleMoveTerm; positivity
    have hL1 : L ≤ 1 := by linarith [hp.gap, hp.valid.chi]
    have hmoves := hp.moves
    unfold tripleMoveSum at hmoves
    linarith [hmoves]
  · simpa only [one_mul] using
      (o.single_unrestricted3 rA gA (by norm_num) le_rfl (gA.cost_full rA) hSX).trans hp.pos0
  · simpa only [← rows3_rot1 H X A B C, one_mul] using
      (o.rot1.single_unrestricted3 rB gB (by norm_num) le_rfl (gB.cost_full rB) hSX).trans hp.pos1
  · simpa only [← rows3_rot2 H X A B C, one_mul] using
      (o.rot2.single_unrestricted3 rC gC (by norm_num) le_rfl (gC.cost_full rC) hSX).trans hp.pos2
  · exact (o.single_unrestricted3 rA gA le_rfl (by norm_num) (gA.cost_negative rA) hSX).trans hp.negSingle
  · simpa only [← rows3_rot1 H X A B C] using
      (o.rot1.single_unrestricted3 rB gB le_rfl (by norm_num) (gB.cost_negative rB) hSX).trans hp.negSingle
  · simpa only [← rows3_rot2 H X A B C] using
      (o.rot2.single_unrestricted3 rC gC le_rfl (by norm_num) (gC.cost_negative rC) hSX).trans hp.negSingle
  · have he := o.test3 (S := X) (D := 1) rA rB rC gA gB gC
      le_rfl (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
      (A.all _) (B.all _) (C.all _) (by rw [mul_one]; exact o.max)
    rw [one_mul] at he
    refine (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (allThree_nn ..)) hSX).trans (he.trans ?_)
    have cA := gA.cost_negative rA
    have cB := gB.cost_negative rB
    have cC := gC.cost_negative rC
    have nnB := pow_nonneg (B.cost_nn o.rot1.nn (gB.nonnegative rB le_rfl (by norm_num))) H
    have nnC := pow_nonneg (C.cost_nn o.rot2.nn (gC.nonnegative rC le_rfl (by norm_num))) H
    have m12 := mul_le_mul cA cB nnB (by positivity)
    have m123 := mul_le_mul m12 cC nnC (by positivity)
    refine m123.trans ((le_of_eq ?_).trans hp.negAll)
    rw [← exp_add, ← exp_add]; congr 1; ring

end Winner3

/-! ## Inductive descent and logarithmic projection -/

def cap3 (u L η : ℝ) (k₀ k₁ k₂ : ℕ) (Y₀ Y₁ Y₂ : Finset ι) : ℝ :=
  exp (u * ((k₀ : ℝ) + k₁ + k₂) + L) *
    (Y₀.card : ℝ) ^ η * (Y₁.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η

theorem cap3_nn (u L η : ℝ) (k₀ k₁ k₂ : ℕ) (Y₀ Y₁ Y₂ : Finset ι) :
    0 ≤ cap3 u L η k₀ k₁ k₂ Y₀ Y₁ Y₂ := by unfold cap3; positivity

structure Arena3 [DecidableEq ι] (G₀ G₁ G₂ : SimpleGraph ι)
    (X Y₀ Y₁ Y₂ : Finset ι) (k₀ k₁ k₂ k_init : ℕ) : Prop where
  col0 : Avoid G₀ (X ∪ Y₀) k₀
  col1 : Avoid G₁ (X ∪ Y₁) k₁
  col2 : Avoid G₂ (X ∪ Y₂) k₂
  onY0 : Avoid G₁ Y₀ k_init ∧ Avoid G₂ Y₀ k_init
  onY1 : Avoid G₀ Y₁ k_init ∧ Avoid G₂ Y₁ k_init
  onY2 : Avoid G₀ Y₂ k_init ∧ Avoid G₁ Y₂ k_init

theorem Arena3.shrink [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {X Y₀ Y₁ Y₂ T₀ T₁ T₂ : Finset ι} {k₀ k₁ k₂ k_init : ℕ}
    (g : Arena3 G₀ G₁ G₂ X Y₀ Y₁ Y₂ k₀ k₁ k₂ k_init)
    (h0 : T₀ ⊆ Y₀) (h1 : T₁ ⊆ Y₁) (h2 : T₂ ⊆ Y₂) :
    Arena3 G₀ G₁ G₂ X T₀ T₁ T₂ k₀ k₁ k₂ k_init :=
  ⟨g.col0.mono (union_subset_union Subset.rfl h0),
   g.col1.mono (union_subset_union Subset.rfl h1),
   g.col2.mono (union_subset_union Subset.rfl h2),
   ⟨g.onY0.1.mono h0, g.onY0.2.mono h0⟩,
   ⟨g.onY1.1.mono h1, g.onY1.2.mono h1⟩,
   ⟨g.onY2.1.mono h2, g.onY2.2.mono h2⟩⟩

theorem Arena3.step0 [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {X Y₀ Y₁ Y₂ : Finset ι} {k₀ k₁ k₂ k_init : ℕ} {v : ι}
    (g : Arena3 G₀ G₁ G₂ X Y₀ Y₁ Y₂ (k₀ + 1) k₁ k₂ k_init) (hv : v ∈ X) :
    Arena3 G₀ G₁ G₂ (nb G₀ X v) (nb G₀ Y₀ v) Y₁ Y₂ k₀ k₁ k₂ k_init := by
  refine ⟨?_, g.col1.mono (union_subset_union nb_sub Subset.rfl),
    g.col2.mono (union_subset_union nb_sub Subset.rfl),
    ⟨g.onY0.1.mono nb_sub, g.onY0.2.mono nb_sub⟩, g.onY1, g.onY2⟩
  rw [← nb_union]; exact g.col0.step (mem_union_left _ hv)

theorem Arena3.step1 [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {X Y₀ Y₁ Y₂ : Finset ι} {k₀ k₁ k₂ k_init : ℕ} {v : ι}
    (g : Arena3 G₀ G₁ G₂ X Y₀ Y₁ Y₂ k₀ (k₁ + 1) k₂ k_init) (hv : v ∈ X) :
    Arena3 G₀ G₁ G₂ (nb G₁ X v) Y₀ (nb G₁ Y₁ v) Y₂ k₀ k₁ k₂ k_init := by
  refine ⟨g.col0.mono (union_subset_union nb_sub Subset.rfl), ?_,
    g.col2.mono (union_subset_union nb_sub Subset.rfl),
    g.onY0, ⟨g.onY1.1.mono nb_sub, g.onY1.2.mono nb_sub⟩, g.onY2⟩
  rw [← nb_union]; exact g.col1.step (mem_union_left _ hv)

theorem Arena3.step2 [DecidableEq ι] {G₀ G₁ G₂ : SimpleGraph ι}
    {X Y₀ Y₁ Y₂ : Finset ι} {k₀ k₁ k₂ k_init : ℕ} {v : ι}
    (g : Arena3 G₀ G₁ G₂ X Y₀ Y₁ Y₂ k₀ k₁ (k₂ + 1) k_init) (hv : v ∈ X) :
    Arena3 G₀ G₁ G₂ (nb G₂ X v) Y₀ Y₁ (nb G₂ Y₂ v) k₀ k₁ k₂ k_init := by
  refine ⟨g.col0.mono (union_subset_union nb_sub Subset.rfl),
    g.col1.mono (union_subset_union nb_sub Subset.rfl), ?_,
    g.onY0, g.onY1, ⟨g.onY2.1.mono nb_sub, g.onY2.2.mono nb_sub⟩⟩
  rw [← nb_union]; exact g.col2.step (mem_union_left _ hv)

private lemma cap3_step0 {u L η : ℝ} {k₀ k₁ k₂ : ℕ} {T₀ Y₀ Y₁ Y₂ : Finset ι}
    (hη : 0 < η) (ht : T₀ ⊆ Y₀) :
    cap3 u L η k₀ k₁ k₂ T₀ Y₁ Y₂ ≤ cap3 u L η (k₀ + 1) k₁ k₂ Y₀ Y₁ Y₂ * exp (-u) := by
  unfold cap3
  have hex : exp (u * ((k₀ : ℝ) + k₁ + k₂) + L) =
      exp (u * ((↑(k₀ + 1) : ℝ) + k₁ + k₂) + L) * exp (-u) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [hex]
  have hpow : (T₀.card : ℝ) ^ η ≤ (Y₀.card : ℝ) ^ η := by gcongr
  have hnn : 0 ≤ exp (u * ((↑(k₀ + 1) : ℝ) + k₁ + k₂) + L) * exp (-u) *
      (Y₁.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η := by positivity
  calc exp (u * ((↑(k₀ + 1) : ℝ) + k₁ + k₂) + L) * exp (-u) *
          (T₀.card : ℝ) ^ η * (Y₁.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η
      = (exp (u * ((↑(k₀ + 1) : ℝ) + k₁ + k₂) + L) * exp (-u) *
          (Y₁.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η) * (T₀.card : ℝ) ^ η := by ring
    _ ≤ (exp (u * ((↑(k₀ + 1) : ℝ) + k₁ + k₂) + L) * exp (-u) *
          (Y₁.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η) * (Y₀.card : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left hpow hnn
    _ = _ := by ring

private lemma cap3_step1 {u L η : ℝ} {k₀ k₁ k₂ : ℕ} {Y₀ T₁ Y₁ Y₂ : Finset ι}
    (hη : 0 < η) (ht : T₁ ⊆ Y₁) :
    cap3 u L η k₀ k₁ k₂ Y₀ T₁ Y₂ ≤ cap3 u L η k₀ (k₁ + 1) k₂ Y₀ Y₁ Y₂ * exp (-u) := by
  unfold cap3
  have hex : exp (u * ((k₀ : ℝ) + k₁ + k₂) + L) =
      exp (u * ((k₀ : ℝ) + ↑(k₁ + 1) + k₂) + L) * exp (-u) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [hex]
  have hpow : (T₁.card : ℝ) ^ η ≤ (Y₁.card : ℝ) ^ η := by gcongr
  have hnn : 0 ≤ exp (u * ((k₀ : ℝ) + ↑(k₁ + 1) + k₂) + L) * exp (-u) *
      (Y₀.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η := by positivity
  calc exp (u * ((k₀ : ℝ) + ↑(k₁ + 1) + k₂) + L) * exp (-u) *
          (Y₀.card : ℝ) ^ η * (T₁.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η
      = (exp (u * ((k₀ : ℝ) + ↑(k₁ + 1) + k₂) + L) * exp (-u) *
          (Y₀.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η) * (T₁.card : ℝ) ^ η := by ring
    _ ≤ (exp (u * ((k₀ : ℝ) + ↑(k₁ + 1) + k₂) + L) * exp (-u) *
          (Y₀.card : ℝ) ^ η * (Y₂.card : ℝ) ^ η) * (Y₁.card : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left hpow hnn
    _ = _ := by ring

private lemma cap3_step2 {u L η : ℝ} {k₀ k₁ k₂ : ℕ} {Y₀ Y₁ T₂ Y₂ : Finset ι}
    (hη : 0 < η) (ht : T₂ ⊆ Y₂) :
    cap3 u L η k₀ k₁ k₂ Y₀ Y₁ T₂ ≤ cap3 u L η k₀ k₁ (k₂ + 1) Y₀ Y₁ Y₂ * exp (-u) := by
  unfold cap3
  have hex : exp (u * ((k₀ : ℝ) + k₁ + k₂) + L) =
      exp (u * ((k₀ : ℝ) + k₁ + ↑(k₂ + 1)) + L) * exp (-u) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [hex]
  have hpow : (T₂.card : ℝ) ^ η ≤ (Y₂.card : ℝ) ^ η := by gcongr
  have hnn : 0 ≤ exp (u * ((k₀ : ℝ) + k₁ + ↑(k₂ + 1)) + L) * exp (-u) *
      (Y₀.card : ℝ) ^ η * (Y₁.card : ℝ) ^ η := by positivity
  calc exp (u * ((k₀ : ℝ) + k₁ + ↑(k₂ + 1)) + L) * exp (-u) *
          (Y₀.card : ℝ) ^ η * (Y₁.card : ℝ) ^ η * (T₂.card : ℝ) ^ η
      = (exp (u * ((k₀ : ℝ) + k₁ + ↑(k₂ + 1)) + L) * exp (-u) *
          (Y₀.card : ℝ) ^ η * (Y₁.card : ℝ) ^ η) * (T₂.card : ℝ) ^ η := by ring
    _ ≤ (exp (u * ((k₀ : ℝ) + k₁ + ↑(k₂ + 1)) + L) * exp (-u) *
          (Y₀.card : ℝ) ^ η * (Y₁.card : ℝ) ^ η) * (Y₂.card : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left hpow hnn
    _ = _ := by ring

private lemma cap3_cut0 {u L η : ℝ} {k₀ k₁ k₂ : ℕ} {Y₀ Y₁ Y₂ : Finset ι}
    (hy : Y₀.Nonempty) (T₀ : Finset ι) :
    cap3 u L η k₀ k₁ k₂ T₀ Y₁ Y₂ =
      cap3 u L η k₀ k₁ k₂ Y₀ Y₁ Y₂ * ((T₀.card : ℝ) ^ η / (Y₀.card : ℝ) ^ η) := by
  have hh : 0 < (Y₀.card : ℝ) := by exact_mod_cast card_pos.mpr hy
  have hp := Real.rpow_pos_of_pos hh η
  unfold cap3; field_simp

private lemma cap3_cut1 {u L η : ℝ} {k₀ k₁ k₂ : ℕ} {Y₀ Y₁ Y₂ : Finset ι}
    (hy : Y₁.Nonempty) (T₁ : Finset ι) :
    cap3 u L η k₀ k₁ k₂ Y₀ T₁ Y₂ =
      cap3 u L η k₀ k₁ k₂ Y₀ Y₁ Y₂ * ((T₁.card : ℝ) ^ η / (Y₁.card : ℝ) ^ η) := by
  have hh : 0 < (Y₁.card : ℝ) := by exact_mod_cast card_pos.mpr hy
  have hp := Real.rpow_pos_of_pos hh η
  unfold cap3; field_simp

private lemma cap3_cut2 {u L η : ℝ} {k₀ k₁ k₂ : ℕ} {Y₀ Y₁ Y₂ : Finset ι}
    (hy : Y₂.Nonempty) (T₂ : Finset ι) :
    cap3 u L η k₀ k₁ k₂ Y₀ Y₁ T₂ =
      cap3 u L η k₀ k₁ k₂ Y₀ Y₁ Y₂ * ((T₂.card : ℝ) ^ η / (Y₂.card : ℝ) ^ η) := by
  have hh : 0 < (Y₂.card : ℝ) := by exact_mod_cast card_pos.mpr hy
  have hp := Real.rpow_pos_of_pos hh η
  unfold cap3; field_simp

theorem triple_descent [Fintype ι] [DecidableEq ι]
    {P : TripleProfile} {G₀ G₁ G₂ : SimpleGraph ι}
    {θ L₀ L p₀ p₁ p₂ J a η u : ℝ} {k₀ k₁ k₂ k_init : ℕ} {Y₀ Y₁ Y₂ : Finset ι}
    (rA : Ready H h₀ J a p₀ θ) (rB : Ready H h₁ J a p₁ θ) (rC : Ready H h₂ J a p₂ θ)
    (hp : TriplePrices P θ L₀ p₀ p₁ p₂ J u)
    (he : 2 * a * J = η) (hη : 0 < η)
    (hpart : ∀ v i : ι, v ≠ i →
      (G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
      (¬ G₀.Adj v i ∧ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
      (¬ G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ G₂.Adj v i))
    (terminal : ∀ (X' Y₀' Y₁' Y₂' : Finset ι) (i₀ i₁ i₂ : ℕ),
      Arena3 G₀ G₁ G₂ X' Y₀' Y₁' Y₂' i₀ i₁ i₂ k_init →
      (Y₀'.card : ℝ) ^ J * (Y₁'.card : ℝ) ^ J * (Y₂'.card : ℝ) ^ J ≤
        cap3 u L η i₀ i₁ i₂ Y₀' Y₁' Y₂' * (0.00001 * exp (-u)))
    (g : Arena3 G₀ G₁ G₂ X Y₀ Y₁ Y₂ k₀ k₁ k₂ k_init) :
    Sweep3 H X (side G₀ p₀ h₀ Y₀) (side G₁ p₁ h₁ Y₁) (side G₂ p₂ h₂ Y₂)
      (cap3 u L η k₀ k₁ k₂ Y₀ Y₁ Y₂) := by
  generalize heq : k₀ + k₁ + k₂ + Y₀.card + Y₁.card + Y₂.card = N
  induction N using Nat.strong_induction_on generalizing k₀ k₁ k₂ X Y₀ Y₁ Y₂ with
  | h N ih =>
    by_contra ht
    have hh : 0 < H := by exact_mod_cast rA.pos
    obtain ⟨hy0, hy1, hy2, δ₀, δ₁, δ₂, α, β, γ, hδ0, hδ1, hδ2, hδ0', hδ1', hδ2',
      o, l0, l1, l2, hfail⟩ :=
      failed_sweep3 hh rA.hpos rB.hpos rC.hpos (cap3_nn ..) rA.lower rB.lower rC.lower ht
    change Y₀.Nonempty at hy0
    change Y₁.Nonempty at hy1
    change Y₂.Nonempty at hy2
    let A := ((side G₀ p₀ h₀ Y₀).shift δ₀).weight α
    let B := ((side G₁ p₁ h₁ Y₁).shift δ₁).weight β
    let C := ((side G₂ p₂ h₂ Y₂).shift δ₂).weight γ
    change Winner3 H X A B C at o
    let W := (δ₀ * δ₁ * δ₂) ^ H
    have hw : 0 < W := by unfold W; positivity
    have hprod : δ₀ * δ₁ * δ₂ ≤ 1 := by
      calc δ₀ * δ₁ * δ₂ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    have hw' : W ≤ 1 := pow_le_one₀ (by positivity) hprod
    change cap3 u L η k₀ k₁ k₂ Y₀ Y₁ Y₂ / W < value3 H X A B C at hfail
    have s0 : Spread A.ν A.Y a := by
      apply o.spread3 rA he
      intro T₀ hT₀
      change T₀ ⊂ Y₀ at hT₀
      have hcard := card_lt_card hT₀
      have hsmall := ih (k₀ + k₁ + k₂ + T₀.card + Y₁.card + Y₂.card) (by omega)
        (g.shrink hT₀.1 Subset.rfl Subset.rfl) rfl δ₀ δ₁ δ₂ hδ0 hδ1 hδ2 hδ0' hδ1' hδ2'
      refine hsmall.mono ?_
      rw [cap3_cut0 hy0, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hfail.le (by positivity)
    have s1 : Spread B.ν B.Y a := by
      apply o.rot1.spread3 rB he
      intro T₁ hT₁
      change T₁ ⊂ Y₁ at hT₁
      have hcard := card_lt_card hT₁
      have hsmall := ih (k₀ + k₁ + k₂ + Y₀.card + T₁.card + Y₂.card) (by omega)
        (g.shrink Subset.rfl hT₁.1 Subset.rfl) rfl δ₀ δ₁ δ₂ hδ0 hδ1 hδ2 hδ0' hδ1' hδ2'
      refine hsmall.rot1.mono ?_
      rw [← value3_rot1 H X A B C, cap3_cut1 hy1, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hfail.le (by positivity)
    have s2 : Spread C.ν C.Y a := by
      apply o.rot2.spread3 rC he
      intro T₂ hT₂
      change T₂ ⊂ Y₂ at hT₂
      have hcard := card_lt_card hT₂
      have hsmall := ih (k₀ + k₁ + k₂ + Y₀.card + Y₁.card + T₂.card) (by omega)
        (g.shrink Subset.rfl Subset.rfl hT₂.1) rfl δ₀ δ₁ δ₂ hδ0 hδ1 hδ2 hδ0' hδ1' hδ2'
      refine hsmall.rot2.mono ?_
      rw [← value3_rot2 H X A B C, cap3_cut2 hy2, ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hfail.le (by positivity)
    refine o.defeats3 rA rB rC (le_add_of_nonneg_right hδ0.le)
      (le_add_of_nonneg_right hδ1.le) (le_add_of_nonneg_right hδ2.le)
      hδ0 hδ1 hδ2 l0 l1 l2 hp (fun v _ i _ ↦ hpart v i) s0 s1 s2 ?_ ?_ ?_ ?_
    · rw [rA.match_pow, rB.match_pow, rC.match_pow]
      have hm := (le_div_self (cap3_nn u L η k₀ k₁ k₂ Y₀ Y₁ Y₂) hw hw').trans hfail.le
      exact (terminal X Y₀ Y₁ Y₂ k₀ k₁ k₂ g).trans (mul_le_mul_of_nonneg_right hm (by positivity))
    · intro v hv
      cases k₀ with
      | zero => exact (Nat.not_lt_zero _ g.col0.pos).elim
      | succ k₀ =>
        have hc := card_le_card (nb_sub (G := G₀) (X := Y₀) (v := v))
        have hsmall := ih (k₀ + k₁ + k₂ + (nb G₀ Y₀ v).card + Y₁.card + Y₂.card) (by omega)
          (g.step0 hv) rfl
        refine (hsmall δ₀ δ₁ δ₂ hδ0 hδ1 hδ2 hδ0' hδ1' hδ2').mono ?_
        refine (div_le_div_of_nonneg_right (cap3_step0 hη nb_sub) hw.le).trans ?_
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hfail.le (exp_pos (-u)).le
    · intro v hv
      cases k₁ with
      | zero => exact (Nat.not_lt_zero _ g.col1.pos).elim
      | succ k₁ =>
        have hc := card_le_card (nb_sub (G := G₁) (X := Y₁) (v := v))
        have hsmall := ih (k₀ + k₁ + k₂ + Y₀.card + (nb G₁ Y₁ v).card + Y₂.card) (by omega)
          (g.step1 hv) rfl
        refine (hsmall δ₀ δ₁ δ₂ hδ0 hδ1 hδ2 hδ0' hδ1' hδ2').mono ?_
        refine (div_le_div_of_nonneg_right (cap3_step1 hη nb_sub) hw.le).trans ?_
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hfail.le (exp_pos (-u)).le
    · intro v hv
      cases k₂ with
      | zero => exact (Nat.not_lt_zero _ g.col2.pos).elim
      | succ k₂ =>
        have hc := card_le_card (nb_sub (G := G₂) (X := Y₂) (v := v))
        have hsmall := ih (k₀ + k₁ + k₂ + Y₀.card + Y₁.card + (nb G₂ Y₂ v).card) (by omega)
          (g.step2 hv) rfl
        refine (hsmall δ₀ δ₁ δ₂ hδ0 hδ1 hδ2 hδ0' hδ1' hδ2').mono ?_
        refine (div_le_div_of_nonneg_right (cap3_step2 hη nb_sub) hw.le).trans ?_
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hfail.le (exp_pos (-u)).le

private lemma lower_part3 {i : ι} {G : SimpleGraph ι} {Y : Finset ι} {p r h : ℝ}
    (hi : i ∈ X) (hd : Degrees G X Y r) (hr : p < r) (H : ℕ) :
    ((r - p) * Y.card) ^ H ≤ ((side G p h Y).weight 1).part H i := by
  apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr.le) (by positivity))
  apply le_max_of_le_left
  simp only [Layer.base, Layer.raw, Layer.weight, side, Pi.one_apply, Real.one_rpow,
    one_mul, mul_one, sum_sub_distrib, sum_link, sum_const, nsmul_eq_mul]
  linarith only [hd i hi]

private lemma band_lower3 {G₀ G₁ G₂ : SimpleGraph ι} {Y₀ Y₁ Y₂ : Finset ι}
    {p₀ p₁ p₂ r₀ r₁ r₂ ε M : ℝ}
    (hx : ε * M ≤ X.card)
    (hd0 : Degrees G₀ X Y₀ r₀) (hd1 : Degrees G₁ X Y₁ r₁) (hd2 : Degrees G₂ X Y₂ r₂)
    (hr0 : p₀ < r₀) (hr1 : p₁ < r₁) (hr2 : p₂ < r₂)
    (hj : Joint3 H X (side G₀ p₀ h₀ Y₀) (side G₁ p₁ h₁ Y₁) (side G₂ p₂ h₂ Y₂) D) :
    ε * M * (((r₀ - p₀) * Y₀.card) ^ H * ((r₁ - p₁) * Y₁.card) ^ H * ((r₂ - p₂) * Y₂.card) ^ H) ≤
      D * ((Y₀.card : ℝ) ^ h₀) ^ H * ((Y₁.card : ℝ) ^ h₁) ^ H * ((Y₂.card : ℝ) ^ h₂) ^ H := by
  have ha := hj 1 1 1 (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
  have heq : ∀ a b : ℝ, ∀ F : SimpleGraph ι, ∀ T : Finset ι,
      (side F a b T).norm H 1 = ((T.card : ℝ) ^ b) ^ H := by
    intro a b F T; simp [Layer.norm, side]
  rw [heq, heq, heq] at ha
  refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) (le_trans ?_ ha)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  have p01 := mul_le_mul (lower_part3 (h := h₀) hi hd0 hr0 H) (lower_part3 (h := h₁) hi hd1 hr1 H)
    (by positivity) (Layer.part_nn ..)
  exact mul_le_mul p01 (lower_part3 (h := h₂) hi hd2 hr2 H) (by positivity)
    (mul_nonneg (Layer.part_nn ..) (Layer.part_nn ..))

/-- **Three-Color Simultaneous-Neighbourhood Diagonal Projection**:
If `TriplePrices P θ L₀ p₀ p₁ p₂ (τ + η) u` holds with `τ * a₂ ≤ u`, then any subset `X ⊆ S`
of density `ε * |S| ≤ |X|` with `Degrees G_c X S r_c` (`p_c < r_c`) in an avoiding 3-coloring
`S` for `(k, k, k)` satisfying the Level-2 terminal bound `|Y'| ≤ exp (a₂ * i + b₂ * k + C₂)`
obeys `(1 + 3 * τ) * log |S| ≤ 3 * (u + τ * b₂) * k + 3 * τ * C₂ + K_const`. -/
theorem triple_joint_log {P : TripleProfile} {θ L₀ p₀ p₁ p₂ r₀ r₁ r₂ τ η u a₂ b₂ ε : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hp0 : 0.16 ≤ p₀) (hp0' : p₀ ≤ 1)
    (hp1 : 0.16 ≤ p₁) (hp1' : p₁ ≤ 1)
    (hp2 : 0.16 ≤ p₂) (hp2' : p₂ ≤ 1)
    (hr0 : p₀ < r₀) (hr1 : p₁ < r₁) (hr2 : p₂ < r₂)
    (hu_a : τ * a₂ ≤ u)
    (prices : TriplePrices P θ L₀ p₀ p₁ p₂ (τ + η) u) (hε : 0 < ε) :
    ∃ K_const : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {G₀ G₁ G₂ : SimpleGraph ι} {C₂ : ℝ} {X W : Finset ι} {k : ℕ},
      (∀ v i : ι, v ≠ i →
        (G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
        (¬ G₀.Adj v i ∧ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
        (¬ G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ G₂.Adj v i)) →
      X ⊆ W → W.Nonempty →
      Avoid G₀ W k → Avoid G₁ W k → Avoid G₂ W k →
      (∀ Y' i, Avoid G₀ Y' i → Avoid G₁ Y' k → Avoid G₂ Y' k →
        (Y'.card : ℝ) ≤ exp (a₂ * i + b₂ * k + C₂)) →
      (∀ Y' i, Avoid G₁ Y' i → Avoid G₀ Y' k → Avoid G₂ Y' k →
        (Y'.card : ℝ) ≤ exp (a₂ * i + b₂ * k + C₂)) →
      (∀ Y' i, Avoid G₂ Y' i → Avoid G₀ Y' k → Avoid G₁ Y' k →
        (Y'.card : ℝ) ≤ exp (a₂ * i + b₂ * k + C₂)) →
      ε * W.card ≤ X.card →
      Degrees G₀ X W r₀ → Degrees G₁ X W r₁ → Degrees G₂ X W r₂ →
      (1 + 3 * τ) * log W.card ≤ 3 * (u + τ * b₂) * k + 3 * τ * C₂ + K_const := by
  let J := τ + η
  have hJ : 0 < J := add_pos hτ hη
  let a := η / (2 * J)
  have ha0 : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by unfold J; linarith)
  have he : 2 * a * J = η := by unfold a; field_simp
  obtain ⟨H, r0, r1, r2⟩ :=
    ((eventually_ready hJ ha0 ha1 hp0 hp0' hθ hθ').and
      ((eventually_ready hJ ha0 ha1 hp1 hp1' hθ hθ').and
        (eventually_ready hJ ha0 ha1 hp2 hp2' hθ hθ'))).exists
  let δ₀ := min ((r₀ - p₀) / 2) 1
  let δ₁ := min ((r₁ - p₁) / 2) 1
  let δ₂ := min ((r₂ - p₂) / 2) 1
  have hδ0 : 0 < δ₀ := lt_min (by linarith) zero_lt_one
  have hδ1 : 0 < δ₁ := lt_min (by linarith) zero_lt_one
  have hδ2 : 0 < δ₂ := lt_min (by linarith) zero_lt_one
  have hpr0 : p₀ + δ₀ < r₀ := by linarith [show δ₀ ≤ (r₀ - p₀) / 2 from min_le_left ..]
  have hpr1 : p₁ + δ₁ < r₁ := by linarith [show δ₁ ≤ (r₁ - p₁) / 2 from min_le_left ..]
  have hpr2 : p₂ + δ₂ < r₂ := by linarith [show δ₂ ≤ (r₂ - p₂) / 2 from min_le_left ..]
  let Wt := (δ₀ * δ₁ * δ₂) ^ H
  have hWt : 0 < Wt := by unfold Wt; positivity
  refine ⟨u - log 0.00001 - log (ε * Wt) -
    (H : ℝ) * (log (r₀ - (p₀ + δ₀)) + log (r₁ - (p₁ + δ₁)) + log (r₂ - (p₂ + δ₂))), ?_⟩
  intro ι _ _ G₀ G₁ G₂ C₂ X W k hpart hXW hWne hk0 hk1 hk2 t0 t1 t2 hx hd0 hd1 hd2
  have hN : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hWne
  have g0 : Arena3 G₀ G₁ G₂ X W W W k k k k :=
    ⟨hk0.mono (union_subset hXW Subset.rfl),
     hk1.mono (union_subset hXW Subset.rfl),
     hk2.mono (union_subset hXW Subset.rfl),
     ⟨hk1, hk2⟩, ⟨hk0, hk2⟩, ⟨hk0, hk1⟩⟩
  let L_off := 3 * τ * (b₂ * k + C₂) + u - log 0.00001
  have hterm : ∀ (X' Y₀' Y₁' Y₂' : Finset ι) (i₀ i₁ i₂ : ℕ),
      Arena3 G₀ G₁ G₂ X' Y₀' Y₁' Y₂' i₀ i₁ i₂ k →
      (Y₀'.card : ℝ) ^ J * (Y₁'.card : ℝ) ^ J * (Y₂'.card : ℝ) ^ J ≤
        cap3 u L_off η i₀ i₁ i₂ Y₀' Y₁' Y₂' * (0.00001 * exp (-u)) := by
    intro X' Y₀' Y₁' Y₂' i₀ i₁ i₂ g
    have b0 : (Y₀'.card : ℝ) ≤ exp ((u / τ) * i₀ + (b₂ * k + C₂)) := by
      refine (t0 Y₀' i₀ (g.col0.mono subset_union_right) g.onY0.1 g.onY0.2).trans (exp_le_exp.mpr ?_)
      have hi0 : (a₂ : ℝ) * i₀ ≤ (u / τ) * i₀ :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hτ).mpr (by linarith)) (Nat.cast_nonneg i₀)
      linarith
    have b1 : (Y₁'.card : ℝ) ≤ exp ((u / τ) * i₁ + (b₂ * k + C₂)) := by
      refine (t1 Y₁' i₁ (g.col1.mono subset_union_right) g.onY1.1 g.onY1.2).trans (exp_le_exp.mpr ?_)
      have hi1 : (a₂ : ℝ) * i₁ ≤ (u / τ) * i₁ :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hτ).mpr (by linarith)) (Nat.cast_nonneg i₁)
      linarith
    have b2 : (Y₂'.card : ℝ) ≤ exp ((u / τ) * i₂ + (b₂ * k + C₂)) := by
      refine (t2 Y₂' i₂ (g.col2.mono subset_union_right) g.onY2.1 g.onY2.2).trans (exp_le_exp.mpr ?_)
      have hi2 : (a₂ : ℝ) * i₂ ≤ (u / τ) * i₂ :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hτ).mpr (by linarith)) (Nat.cast_nonneg i₂)
      linarith
    have p0 := Real.rpow_le_rpow (by positivity) b0 hτ.le
    have p1 := Real.rpow_le_rpow (by positivity) b1 hτ.le
    have p2 := Real.rpow_le_rpow (by positivity) b2 hτ.le
    unfold J
    rw [Real.rpow_add_of_nonneg (by positivity) hτ.le hη.le,
        Real.rpow_add_of_nonneg (by positivity) hτ.le hη.le,
        Real.rpow_add_of_nonneg (by positivity) hτ.le hη.le]
    have m0 := mul_le_mul_of_nonneg_right p0 (show 0 ≤ (Y₀'.card : ℝ) ^ η by positivity)
    have m1 := mul_le_mul_of_nonneg_right p1 (show 0 ≤ (Y₁'.card : ℝ) ^ η by positivity)
    have m2 := mul_le_mul_of_nonneg_right p2 (show 0 ≤ (Y₂'.card : ℝ) ^ η by positivity)
    have m01 := mul_le_mul m0 m1 (by positivity) (by positivity)
    have m012 := mul_le_mul m01 m2 (by positivity) (by positivity)
    refine m012.trans_eq ?_
    have hexp_eq :
        exp ((u / τ) * i₀ + (b₂ * k + C₂)) ^ τ *
        exp ((u / τ) * i₁ + (b₂ * k + C₂)) ^ τ *
        exp ((u / τ) * i₂ + (b₂ * k + C₂)) ^ τ =
        exp (u * ((i₀ : ℝ) + i₁ + i₂) + L_off) * (0.00001 * exp (-u)) := by
      have h1e5 : (0.00001 : ℝ) = exp (log 0.00001) := (Real.exp_log (by norm_num)).symm
      calc exp ((u / τ) * i₀ + (b₂ * k + C₂)) ^ τ *
              exp ((u / τ) * i₁ + (b₂ * k + C₂)) ^ τ *
              exp ((u / τ) * i₂ + (b₂ * k + C₂)) ^ τ
          = exp (((u / τ) * i₀ + (b₂ * k + C₂)) * τ +
                 ((u / τ) * i₁ + (b₂ * k + C₂)) * τ +
                 ((u / τ) * i₂ + (b₂ * k + C₂)) * τ) := by
              rw [← exp_mul, ← exp_mul, ← exp_mul, ← exp_add, ← exp_add]
        _ = exp ((u * ((i₀ : ℝ) + i₁ + i₂) + L_off) + (log 0.00001 + (-u))) := by
              congr 1; unfold L_off; field_simp [hτ.ne']; ring
        _ = exp (u * ((i₀ : ℝ) + i₁ + i₂) + L_off) * (0.00001 * exp (-u)) := by
              rw [exp_add (u * ((i₀ : ℝ) + i₁ + i₂) + L_off), exp_add (log 0.00001), ← h1e5]
    unfold cap3
    calc (exp ((u / τ) * i₀ + (b₂ * k + C₂)) ^ τ * (Y₀'.card : ℝ) ^ η) *
            (exp ((u / τ) * i₁ + (b₂ * k + C₂)) ^ τ * (Y₁'.card : ℝ) ^ η) *
            (exp ((u / τ) * i₂ + (b₂ * k + C₂)) ^ τ * (Y₂'.card : ℝ) ^ η)
        = (exp ((u / τ) * i₀ + (b₂ * k + C₂)) ^ τ *
            exp ((u / τ) * i₁ + (b₂ * k + C₂)) ^ τ *
            exp ((u / τ) * i₂ + (b₂ * k + C₂)) ^ τ) *
            ((Y₀'.card : ℝ) ^ η * (Y₁'.card : ℝ) ^ η * (Y₂'.card : ℝ) ^ η) := by ring
      _ = _ := by rw [hexp_eq]; ring
  have hj := triple_descent r0 r1 r2 prices he hη hpart hterm g0
    δ₀ δ₁ δ₂ hδ0 hδ1 hδ2 (min_le_right ..) (min_le_right ..) (min_le_right ..)
  have hl := band_lower3 hx hd0 hd1 hd2 hpr0 hpr1 hpr2 hj
  have hh := mul_le_mul_of_nonneg_right hl hWt.le
  have hrhs :
      cap3 u L_off η k k k W W W / Wt *
        ((W.card : ℝ) ^ (1 - (H : ℝ)⁻¹ * J)) ^ H *
        ((W.card : ℝ) ^ (1 - (H : ℝ)⁻¹ * J)) ^ H *
        ((W.card : ℝ) ^ (1 - (H : ℝ)⁻¹ * J)) ^ H * Wt =
      exp (u * ((k : ℝ) + k + k) + L_off) *
        (W.card : ℝ) ^ (3 * η + 3 * ((1 - (H : ℝ)⁻¹ * J) * H)) := by
    unfold cap3
    have hpowH : ((W.card : ℝ) ^ (1 - (H : ℝ)⁻¹ * J)) ^ H =
        (W.card : ℝ) ^ ((1 - (H : ℝ)⁻¹ * J) * H) :=
      (Real.rpow_mul_natCast hN.le _ H).symm
    rw [hpowH]
    have hrp : (W.card : ℝ) ^ (3 * η + 3 * ((1 - (H : ℝ)⁻¹ * J) * H)) =
        (W.card : ℝ) ^ η * (W.card : ℝ) ^ η * (W.card : ℝ) ^ η *
        (W.card : ℝ) ^ ((1 - (H : ℝ)⁻¹ * J) * H) *
        (W.card : ℝ) ^ ((1 - (H : ℝ)⁻¹ * J) * H) *
        (W.card : ℝ) ^ ((1 - (H : ℝ)⁻¹ * J) * H) := by
      simp only [← Real.rpow_add hN]
      congr 1; ring
    rw [hrp]
    field_simp [hWt.ne']
  rw [hrhs] at hh
  have hm_pow : 3 * η + 3 * ((1 - (H : ℝ)⁻¹ * J) * H) = 3 * (H : ℝ) - 3 * τ := by
    have hm := r0.match_pow
    unfold J at hm
    linarith
  rw [hm_pow] at hh
  have hlhs_pos : 0 < ε * W.card *
      (((r₀ - (p₀ + δ₀)) * W.card) ^ H * ((r₁ - (p₁ + δ₁)) * W.card) ^ H *
       ((r₂ - (p₂ + δ₂)) * W.card) ^ H) * Wt := by
    have : 0 < r₀ - (p₀ + δ₀) := sub_pos.mpr hpr0
    have : 0 < r₁ - (p₁ + δ₁) := sub_pos.mpr hpr1
    have : 0 < r₂ - (p₂ + δ₂) := sub_pos.mpr hpr2
    positivity
  have hlog := log_le_log hlhs_pos hh
  have d0_pos : 0 < r₀ - (p₀ + δ₀) := sub_pos.mpr hpr0
  have d1_pos : 0 < r₁ - (p₁ + δ₁) := sub_pos.mpr hpr1
  have d2_pos : 0 < r₂ - (p₂ + δ₂) := sub_pos.mpr hpr2
  have hlhs_eq :
      log (ε * W.card *
        (((r₀ - (p₀ + δ₀)) * W.card) ^ H * ((r₁ - (p₁ + δ₁)) * W.card) ^ H *
         ((r₂ - (p₂ + δ₂)) * W.card) ^ H) * Wt) =
      log (ε * Wt) + (1 + 3 * (H : ℝ)) * log W.card +
        (H : ℝ) * (log (r₀ - (p₀ + δ₀)) + log (r₁ - (p₁ + δ₁)) + log (r₂ - (p₂ + δ₂))) := by
    have hmul1 : ε * W.card *
        (((r₀ - (p₀ + δ₀)) * W.card) ^ H * ((r₁ - (p₁ + δ₁)) * W.card) ^ H *
         ((r₂ - (p₂ + δ₂)) * W.card) ^ H) * Wt =
        (ε * Wt) * (W.card : ℝ) * (r₀ - (p₀ + δ₀)) ^ H *
        (r₁ - (p₁ + δ₁)) ^ H * (r₂ - (p₂ + δ₂)) ^ H * (W.card : ℝ) ^ (3 * H) := by
      rw [mul_pow, mul_pow, mul_pow, pow_mul]
      ring
    rw [hmul1,
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, log_pow]
    push_cast
    ring
  have hrhs_eq :
      log (exp (u * ((k : ℝ) + k + k) + L_off) * (W.card : ℝ) ^ (3 * (H : ℝ) - 3 * τ)) =
      (u * ((k : ℝ) + k + k) + L_off) + (3 * (H : ℝ) - 3 * τ) * log W.card := by
    rw [log_mul (by positivity) (by positivity), log_exp, Real.log_rpow hN]
  rw [hlhs_eq, hrhs_eq] at hlog
  unfold L_off at hlog
  linarith

end Core

end TruthMines.Results.ThreeColorDiagonalRamsey
