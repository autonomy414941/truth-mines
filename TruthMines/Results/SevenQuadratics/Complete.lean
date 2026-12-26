module

public import TruthMines.Results.SevenQuadratics.SmallMass
public import TruthMines.Results.SevenQuadratics.Window

/-! A power bound in terms of any admissible integer parameter. -/

@[expose] public section

open Finset ZMod
open scoped Classical ComplexConjugate
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ} [NeZero q] {Q : Form}

def numerators (q : ℕ) [NeZero q] := (univ : Finset (ZMod q)).filter IsUnit

def shifts (Q : Form) (q : ℕ) [NeZero q] : Finset (V (ZMod q)) :=
  univ.filter Q.kernel

lemma complete_window {r : ZMod q} (hr : IsUnit r) :
    Window (stdAddChar.mulShift r) univ univ (fun _ ↦ 1) q (fun a ↦ a = 0) := by
  have he (a : ZMod q) :
      transform (stdAddChar.mulShift r) univ (fun _ ↦ 1) a =
        if a = 0 then (q : ℂ) else 0 := by
    simp only [transform, Complex.ofReal_one, one_mul, AddChar.mulShift_apply]
    have hh := ortho (r*a)
    have hz : r*a = 0 ↔ a = 0 := by simpa using (hr.mul_right_inj (b := a) (c := 0))
    simp only [hz] at hh
    rw [← hh]
    exact sum_congr rfl fun x _ ↦ by rw [mul_left_comm]
  refine ⟨Subset.refl _,fun _ _ ↦ le_rfl,fun _ _ ↦ zero_le_one,?_,?_⟩
  · intro a
    rw [he]
    split <;> simp
  intro a ha
  simp [he,ha]

lemma corr_mod (r : ZMod q) (f : ZMod q → ℂ) (u v : ZMod q) :
    corr (stdAddChar.mulShift r) univ f u v = ambSum f (u,r*v) := by
  rw [amb_transform]
  simp [corr,slice, AddChar.mulShift_apply,mul_assoc]

lemma testDiff_mod (Q : Form) (q : ℕ) [NeZero q] :
    testDiff Q univ (fun a ↦ a = 0) = shifts Q q := by
  ext d
  simp only [testDiff,mem_filter,mem_cube,mem_univ,forall_const,true_and,shifts,Form.kernel]

lemma complete_eq (Q : Form) (r : ZMod q) (f : I → ZMod q → ℂ) (g h : ZMod q → ℂ) :
    complete Q f g h r = expBox Q (stdAddChar.mulShift r) univ f g h := by
  have he : cube (univ : Finset (ZMod q)) ×ˢ univ ×ˢ univ =
      (univ : Finset (Pts (ZMod q))) := by ext; simp [mem_cube]
  rw [expBox,he]
  rfl

variable {f : I → ZMod q → ℂ} {g h : ZMod q → ℂ}

lemma complete_sq (Q : Form) (f : I → ZMod q → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1)
    {r : ZMod q} (hr : IsUnit r) :
    ‖complete Q f g h r‖^2 ≤
      (q:ℝ)^9 * ∑ d ∈ shifts Q q, five (obsWeight Q f) (r,d) := by
  rw [complete_eq]
  have hb := five_corr Q (complete_window hr) (AddChar.norm_apply _)
    (T := univ) (fun _ _ _ _ ↦ mem_univ _) f (fun x _ ↦ hg x) (fun x _ ↦ hh x)
  refine hb.trans_eq ?_
  simp only [testDiff_mod, card_univ,ZMod.card, corr_mod,amb_scale,prod_mul_distrib,
    prod_const, I, Fintype.card_fin, ← mul_sum]
  change (q:ℝ)^2 * ((q:ℝ)^2 * ((q:ℝ)^5 * ∑ d ∈ shifts Q q,
    five (obsWeight Q f) (r,d))) = _
  ring

lemma complete_cs (Q : Form) (f : I → ZMod q → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1)
    {R : Finset (ZMod q)} (hr : R ⊆ numerators q) :
    (∑ r ∈ R, ‖complete Q f g h r‖)^2 ≤ (#R:ℝ) * ((q:ℝ)^9 *
      ∑ p ∈ R ×ˢ shifts Q q, five (obsWeight Q f) p) := by
  refine (real_cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [sum_product, mul_sum]
  exact sum_le_sum fun r hu ↦ complete_sq Q f hg hh (mem_filter.mp (hr hu)).2

lemma complete_saving (hQ : Q.Generic) (hhq : Q.height ≤ K) (ht : #q.divisors ≤ K)
    (hq : K ^ savingExp Q < q) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    (K:ℝ) * ∑ r ∈ numerators q, ‖complete Q f g h r‖ ≤ 4 * (q:ℝ)^6 := by
  let E := numerators q ×ˢ shifts Q q
  let B := heavyRows Q f K E
  let U := (numerators q).filter fun r ↦ r ∈ B
  let T := (numerators q).filter fun r ↦ r ∉ B
  let W := five (obsWeight Q f)
  let A (r) := ‖complete Q f g h r‖
  have hgE (p) (hp : p ∈ E) : Q.good p :=
    ⟨(mem_filter.mp (mem_product.mp hp).1).2,(mem_filter.mp (mem_product.mp hp).2).2⟩
  have hk := (height_two Q).trans hhq
  have hu : (K:ℝ)^5 * #U ≤ (q:ℝ) := by
    have hu' : U ⊆ B := fun _ h ↦ (mem_filter.mp h).2
    have hl := heavy_rows hQ hgE hhq ht hf
    exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < K by omega)
      (by decide : 5 ≤ 16)) (card_le_card hu')).trans hl
  have hU : (K:ℝ) * ∑ r ∈ U, A r ≤ (q:ℝ)^6 := by
    have hs : U ⊆ numerators q := filter_subset _ _
    have hW : ∑ p ∈ U ×ˢ shifts Q q, W p ≤ (K:ℝ)^3 * (q:ℝ)^2 :=
      total_mass hQ (fun p hp ↦ hgE p (product_subset_product hs (Subset.refl _) hp)) hhq ht hf
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    calc
      _ ≤ (K:ℝ)^2 * (#U * ((q:ℝ)^9 * ∑ p ∈ U ×ˢ shifts Q q, W p)) :=
        mul_le_mul_of_nonneg_left (complete_cs Q f hg hh hs) (by positivity)
      _ ≤ (K:ℝ)^2 * (#U * ((q:ℝ)^9 * ((K:ℝ)^3 * (q:ℝ)^2))) := by gcongr
      _ = ((K:ℝ)^5 * #U) * (q:ℝ)^11 := by ring
      _ ≤ (q:ℝ) * (q:ℝ)^11 := by gcongr
      _ = _ := by ring
  have hT : (K:ℝ) * ∑ r ∈ T, A r ≤ 3 * (q:ℝ)^6 := by
    have hs : T ⊆ numerators q := filter_subset _ _
    have hW : (K:ℝ)^2 * ∑ p ∈ T ×ˢ shifts Q q, W p ≤ 6 * (q:ℝ)^2 :=
      light_mass hQ hgE hhq ht hf hq (product_subset_product hs (Subset.refl _))
        (fun _ hp ↦ (mem_filter.mp (mem_product.mp hp).1).2)
    have hcard : (#T : ℝ) ≤ q := by
      exact_mod_cast (card_le_univ T).trans_eq (ZMod.card q)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    calc
      _ ≤ (K:ℝ)^2 * (#T * ((q:ℝ)^9 * ∑ p ∈ T ×ˢ shifts Q q, W p)) :=
        mul_le_mul_of_nonneg_left (complete_cs Q f hg hh hs) (by positivity)
      _ = #T * ((q:ℝ)^9 * ((K:ℝ)^2 * ∑ p ∈ T ×ˢ shifts Q q, W p)) := by ring
      _ ≤ #T * ((q:ℝ)^9 * (6 * (q:ℝ)^2)) := by gcongr
      _ ≤ (q:ℝ) * ((q:ℝ)^9 * (9 * (q:ℝ)^2)) := by gcongr; norm_num
      _ = _ := by ring
  rw [← sum_filter_add_sum_filter_not (numerators q) (fun r ↦ r ∈ B), mul_add]
  exact (add_le_add hU hT).trans_eq (by ring)

end TruthMines.Results.SevenQuadratics
