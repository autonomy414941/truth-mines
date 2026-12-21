module

public import TruthMines.NaiveCorners.Probe
public import TruthMines.NaiveCorners.MainTerm

/-! # Austin's Question 1 for finite groups

The sets of popular differences in Theorem B of Tim Austin,
*Ajtai–Szemerédi theorems over quasirandom groups*, are uniformly
left-syndetic. Both the needed quasirandomness and the number of
translates are polynomial in the reciprocal tolerance.
-/

@[expose] public section

noncomputable section
namespace TruthMines.NaiveCorners
open Finset
open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] {n : ℕ} [NeZero n]
local notation "T" => Fin n → G
local notation "B" => G → G → ℝ

private def total (g : T → T → T → G) (w : G → ℝ) :=
  𝔼 r, 𝔼 a, 𝔼 b, probe r a b (g r a b) w

private lemma error_lower (qr : Quasirandom G n) (f u v : B)
    (bf : ∀ x y, |f x y| ≤ 1) (bu : ∀ x y, |u x y| ≤ 1) (bv : ∀ x y, |v x y| ≤ 1)
    (hu : ∀ y, 𝔼 x, u x y = 0) (g : T → T → T → G)
    {ε : ℝ} (he : 0 < ε) (hn : 5 / (n:ℝ) ≤ (ε / 2)^8) :
    -(ε / 2) ≤ total g (form f u v) := by
  have p := (probe_uniform qr f u v bf bu bv hu g).trans hn
  let z := total g (form f u v)
  have h : |z| ^ 8 ≤ (ε / 2)^8 := by
    rw [show (8:ℕ) = 2*2*2 by decide, pow_mul,pow_mul,sq_abs]
    exact p
  exact (abs_le.mp ((pow_le_pow_iff_left₀ (abs_nonneg z) (by positivity)
    (by decide : (8:ℕ) ≠ 0)).mp h)).1

private lemma total_lower (qr : Quasirandom G n) (f : B)
    (hf : ∀ x y, 0 ≤ f x y) (bf : ∀ x y, |f x y| ≤ 1)
    (g : T → T → T → G) {ε : ℝ} (he : 0 < ε) (hn : 5 / (n:ℝ) ≤ (ε / 2)^8) :
    (𝔼 x, 𝔼 y, f x y)^3 - ε ≤ total g (form f f f) := by
  let m (v : B) : B := fun _ y => 𝔼 z, v z y
  let u (v : B) : B := fun x y => v x y - m v x y
  have z (v : B) (y : G) : 𝔼 x, u v x y = 0 := by
    simp only [u,m,expect_sub_distrib,Fintype.expect_const,sub_self]
  have bd (v : B) (p : ∀ x y, 0 ≤ v x y) (q : ∀ x y, |v x y| ≤ 1) (x y : G) :
      |u v x y| ≤ 1 := by
    have a := abs_le.mp (q x y)
    have b := abs_le.mp (avg_abs fun t => q t y)
    have c := p x y
    have d : 0 ≤ 𝔼 t, v t y := expect_nonneg fun t _ => p t y
    unfold u m
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let w := flipped f
  let main := 𝔼 x, 𝔼 y, f x y * ((𝔼 z, f z y) * (𝔼 z, f x z))
  have p1 := error_lower qr f (u f) f bf (bd f hf bf) bf (z f) g he hn
  have p2 := error_lower qr w (u w) (flipped (m f)) (fun x y => bf y x)
    (bd w (fun x y => hf y x) (fun x y => bf y x))
    (fun x _ => avg_abs fun t => bf t x) (z w) g he hn
  have split (t : G) : form f f f t =
      main + form f (u f) f t + form w (u w) (flipped (m f)) t := by
    unfold form main
    rw [expect_comm (f := fun x y => w x y * (u w (t*x) y * flipped (m f) x (t*y)))]
    simp only [← expect_add_distrib]
    refine avg_eq fun x => avg_eq fun y => ?_
    dsimp [w,u,m,flipped]
    ring
  have eq : total g (form f f f) =
      main + total g (form f (u f) f) + total g (form w (u w) (flipped (m f))) := by
    simp only [total, probe, split, expect_add_distrib, Fintype.expect_const]
  have low : (𝔼 x, 𝔼 y, f x y)^3 ≤ main := path_bound f hf
  linarith only [eq,p1,p2,low]

private lemma strict_avg {X : Type*} [Fintype X] [Nonempty X] {f : X → ℝ} {a : ℝ}
    (h : ∀ x, f x < a) : (𝔼 x, f x) < a :=
  expect_lt (fun x _ => (h x).le)
    (let x := Classical.arbitrary X; ⟨x,mem_univ _,h x⟩)

/-- Explicit parameters. The covering set has size at most `n³` as soon as the
quasirandomness is at least `n ≥ 5 (2/ε)⁸`. -/
theorem syndetic_bound [DecidableEq G] (qr : Quasirandom G n)
    (A : Finset (G × G)) {ε : ℝ} (he : 0 < ε) (hn : 5 / (n:ℝ) ≤ (ε / 2)^8) :
    ∃ H : Finset G, H.card ≤ n^3 ∧ ∀ g : G, ∃ h ∈ H,
      density A ^ 3 - ε ≤ corners A (h * g) := by
  let f : B := fun x y => if (x,y) ∈ A then 1 else 0
  have hf (x y : G) : 0 ≤ f x y := by unfold f; split <;> simp
  have bf (x y : G) : |f x y| ≤ 1 := by unfold f; split <;> simp
  have d : (𝔼 x, 𝔼 y, f x y) = density A := by
    simp only [Fintype.expect_eq_sum_div_card, ← sum_div, ← Fintype.sum_prod_type' f]
    simp [f, density, sq, div_div]
  have ct (t : G) : form f f f t = corners A t := by
    refine avg_eq fun x => avg_eq fun y => ?_
    simp only [f]
    split_ifs <;> simp_all only [mul_zero,one_mul,zero_mul,not_true_eq_false,
      and_self,and_true,and_false]
  let S (r a b : T) := (univ : Finset (Fin n × Fin n × Fin n)).image
      (fun z => r z.1 * (a z.2.1 * b z.2.2))
  have size (r a b : T) : (S r a b).card ≤ n^3 := by
    refine card_image_le.trans ?_
    simp [pow_succ, mul_assoc]
  by_contra! h
  have bad (r a b : T) := h (S r a b) (size r a b)
  choose g hg using bad
  have hi : total g (form f f f) < density A ^ 3 - ε := by
    refine strict_avg fun r => strict_avg fun a => strict_avg fun b =>
      strict_avg fun j => strict_avg fun l => strict_avg fun i => ?_
    rw [ct, ← mul_assoc]
    exact hg r a b _ (mem_image.mpr ⟨(i,j,l), mem_univ _, rfl⟩)
  rw [← d] at hi
  exact hi.not_ge (total_lower qr f hf bf g he hn)

/-- The good steps of Austin's Theorem B are uniformly left-syndetic.
For every `g`, one of the tested steps `h * g` is good, so the left translates
of the good set by the inverses of members of `H` cover the group. -/
theorem popular_naive_corners_syndetic (ε : ℝ) (hε : 0 < ε) :
    ∃ D K : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      Quasirandom G D → ∀ A : Finset (G × G), ∃ H : Finset G, H.card ≤ K ∧
        ∀ g : G, ∃ h ∈ H, density A ^ 3 - ε ≤ corners A (h * g) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (5 / (ε / 2)^8)
  have hp : (0:ℝ) < m := lt_trans (by positivity) hm
  have : NeZero m := ⟨(by exact_mod_cast hp : 0 < m).ne'⟩
  refine ⟨m, m^3, fun G _ _ _ qr A => syndetic_bound qr A hε ?_⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp hm).le

end TruthMines.NaiveCorners
