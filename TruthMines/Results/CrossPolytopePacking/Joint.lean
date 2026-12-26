module

public import TruthMines.Results.CrossPolytopePacking.Projections
public import TruthMines.Results.CrossPolytopePacking.Rate

/-!
# Forcing a large inner product in the full cut embedding

A spherical test on just one projection leaves the other directions
uncontrolled pointwise. We multiply the two tests and retain the whole
positive semidefinite Gram matrix of the residual.
-/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {α ι : Type} [Fintype α] [Fintype ι] {n d : ℕ}

private lemma remove_dir (e x y : ι → ℝ) (he : inner e e = 1) :
    inner (fun i => x i - inner x e * e i) (fun i => y i - inner y e * e i) =
      inner x y - inner x e * inner y e := by
  calc
    _ = inner x y - inner x e * inner e y - inner y e * inner x e +
        (inner x e * inner y e) * inner e e := by
      let a := ∑ i, x i * e i
      let b := ∑ i, y i * e i
      change (∑ i, (x i - a * e i) * (y i - b * e i)) =
        (∑ i, x i * y i) - a * (∑ i, e i * y i) - b * a + a * b * (∑ i, e i * e i)
      rw [mul_sum, show b * a = ∑ i, b * (x i * e i) from mul_sum ..,
        mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [he, inner_comm e y]; ring

private lemma residual (v : α → ι → ℝ) (e f : ι → ℝ) (he : inner e e = 1)
    (hf : inner f f = 1) (hef : inner e f = 0) :
    Positive (fun x y => inner (v x) (v y) -
      (inner (v x) e * inner (v y) e + inner (v x) f * inner (v y) f)) := by
  let w (x : α) (i : ι) := v x i - inner (v x) e * e i
  have hw (x : α) : inner (w x) f = inner (v x) f := by
    have hh : inner (w x) f = inner (v x) f - inner (v x) e * inner e f := by
      change (∑ i, w x i * f i) = (∑ i, v x i * f i) - inner (v x) e * (∑ i, e i * f i)
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by unfold w; ring
    rw [hh, hef, mul_zero, sub_zero]
  refine (Positive.gram (fun x i => w x i - inner (w x) f * f i)).congr fun x y => ?_
  rw [remove_dir f _ _ hf, hw, hw, show inner (w x) (w y) = _ from remove_dir e (v x) (v y) he]
  ring

private lemma rate_scale {t R a : ℝ} (h : HasRate t R (Fintype.card ι))
    (v : α → ι → ℝ) (ha : 0 < a) (hv : ∀ x, inner (v x) (v x) = a) :
    ∃ D : ℕ, (D : ℝ) ≤ exp (R * Fintype.card ι) ∧
      Test (fun x y => inner (v x) (v y)) (a*t) D := by
  obtain ⟨D, hD, h⟩ := h
  have hp (x : α) : 0 < inner (v x) (v x) := by rwa [hv]
  have hs := (h rfl (fun x => unit (v x)) (fun x => unit_norm (hp x))).scale ha.le
  have he (x y : α) : inner (v x) (v y) =
      a * inner (unit (v x)) (unit (v y)) := by
    conv_rhs => rw [inner]
    simp only [unit, hv, div_mul_div_comm, Real.mul_self_sqrt ha.le, ← sum_div]
    exact (mul_div_cancel₀ _ ha.ne').symm
  exact ⟨D, hD, by simp_rw [he]; exact hs⟩

/-- Sufficient parameters for the two tests and the metric estimate. -/
structure Parameters (d n : ℕ) [NeZero d] : Prop where
  blocks : (3 : ℝ) ≤ d
  dim : (0 : ℝ) < n
  first : HasRate 0.272 0.096852 n
  second : HasRate 0.052 0.005634 n
  overhead : 1000000 ≤ exp (0.000014 * n)
  proj₁ : n * 0.51399 ≤ mass n (fun j : Fin d => (proj firstDir j)^2)
  proj₂ : n * 0.16332 ≤ mass n (fun j : Fin d => (proj secondDir j)^2)
  diagonal : mass n (cost (d := d)) ≤ n * 1.000002
  endpoint : mass n (breadth (d := d)) ≤ n * 0.000002
  entropy : n * (1.997634 - log d) ≤ mass n (fun j : Fin d => log (breadth j))

variable [NeZero d]

theorem parameters (hd : (1000 : ℝ) ≤ d) (hl : 4 * (1 + log d) ≤ 0.000001 * d) :
    ∀ᶠ n : ℕ in atTop, Parameters d n := by
  have h : (3 : ℝ) ≤ d := by linarith
  have h₁ : d * (0.51399 : ℝ) < ∑ j : Fin d, (proj firstDir j)^2 :=
    lt_trans (by linarith : d * (0.51399 : ℝ) < d * (0.514 : ℝ)) (first_mass h)
  have h₂ : d * (0.16332 : ℝ) < ∑ j : Fin d, (proj secondDir j)^2 :=
    lt_trans (by linarith : d * (0.16332 : ℝ) < d * (49/300 : ℝ)) (second_mass h)
  have h₃ : (∑ j : Fin d, cost j) < d * (1.000002 : ℝ) := by linarith [cost_sum d]
  have h₄ : (∑ j : Fin d, breadth j) < d * (0.000002 : ℝ) := by linarith [breadth_sum d]
  have ht : Tendsto (fun n : ℕ => 0.000014 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    first_rate, second_rate, ht.eventually (tendsto_exp_atTop.eventually
      (eventually_ge_atTop 1000000)), mass_bound h₁, mass_bound h₂, mass_upper h₃,
    mass_upper h₄, mass_bound (log_breadth hd hl)] with n hn hf hs he ha hb hc hw hz
  exact ⟨h, hn, hf, hs, he, ha, hb, hc, hw, hz⟩

def gram (B : α → ι → Fin d) (x y : α) : ℝ := ∑ i, inner (cut (B x i)) (cut (B y i))

private lemma joint_test (p : Parameters d (Fintype.card ι)) (B : α → ι → Fin d)
    (hB : ∀ x (f : Fin d → ℝ), (∑ i, f (B x i)) = mass (Fintype.card ι) f) :
    ∃ D : ℕ, (D : ℝ) ≤ exp (0.102486 * Fintype.card ι) ∧
      Test (gram B) (0.148291 * Fintype.card ι) D := by
  let n := Fintype.card ι
  let E (e : Fin d → ℝ) := mass n (fun j => (proj e j)^2)
  let v (e : Fin d → ℝ) (x : α) (i : ι) := proj e (B x i)
  have he (e : Fin d → ℝ) (x : α) : inner (v e x) (v e x) = E e := by
    rw [inner]
    simp_rw [← sq]
    exact hB x (fun j => (proj e j)^2)
  have h₁ : 0 < E firstDir := (mul_pos p.dim (by norm_num)).trans_le p.proj₁
  have h₂ : 0 < E secondDir := (mul_pos p.dim (by norm_num)).trans_le p.proj₂
  obtain ⟨D, hD, ht⟩ := rate_scale p.first _ h₁ (he firstDir)
  obtain ⟨D', hD', ht'⟩ := rate_scale p.second _ h₂ (he secondDir)
  refine ⟨D*D', ?_, (ht.add ht' |>.weaken ?_).extend ?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul hD hD' (by positivity) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  · unfold E n
    linarith only [p.proj₁, p.proj₂, p.dim]
  · have hh (i : ι) := residual (fun x => cut (B x i)) (unit firstDir) (unit secondDir)
      (unit_norm (firstDir_pos p.blocks)) (unit_norm (secondDir_pos p.blocks))
      (unit_cross (orthogonal d))
    simp only [gram, inner, ← sum_add_distrib, ← sum_sub_distrib]
    exact Positive.sum _ (fun i x y => inner (cut (B x i)) (cut (B y i)) -
      (v firstDir x i * v firstDir y i + v secondDir x i * v secondDir y i)) (fun i _ => hh i)

theorem large_inner (p : Parameters d (Fintype.card ι)) (B : α → ι → Fin d)
    (hB : ∀ x (f : Fin d → ℝ), (∑ i, f (B x i)) = mass (Fintype.card ι) f)
    (hc : exp (0.10250 * Fintype.card ι) < Fintype.card α) :
    ∃ x y, x ≠ y ∧ 0.14829 * Fintype.card ι < gram B x y := by
  obtain ⟨D, hD, ht⟩ := joint_test p B hB
  by_contra! h
  have hd (x : α) : gram B x x ≤ Fintype.card ι * (1.000002 : ℝ) :=
    (hB x cost).trans_le p.diagonal
  have h' := ht.bound (δ := 0.000001 * Fintype.card ι) (mul_pos (by norm_num) p.dim)
    p.dim.le (fun x => by linarith [hd x, p.dim]) (fun x y hxy => by linarith [h x y hxy])
  have ha : Fintype.card α ≤ 1000000 * (D : ℝ) := by
    apply le_of_mul_le_mul_left _ p.dim
    linarith only [h']
  have hb := mul_le_mul p.overhead hD (by positivity) (exp_pos _).le
  rw [← exp_add, ← add_mul, show (0.000014 : ℝ) + 0.102486 = 0.10250 by norm_num] at hb
  exact hc.not_ge (ha.trans hb)

end TruthMines.Results.CrossPolytopePacking
