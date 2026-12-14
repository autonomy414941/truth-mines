import TruthMines.CubicSurfaces.PrimeCover

/-! # Uniformity in the coefficients of the projected curve -/

open Finset MvPolynomial Filter
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {X K d : ℕ} {p : Curve} {v : Power → ℤ} {s : Finset Point}

lemma exceptional_card (hp : Prime p) (hd : p.totalDegree ≤ d)
    {i : Fin 2} (hg : pderiv i (shadow p.totalDegree p.support v) ≠ 0)
    (hs : ∀ x ∈ s, x 3 ≠ 0 ∧ eval (proj x) p = 0 ∧
      part (cone p.totalDegree p.support v) (ax i) x = 0)
    (hi : Set.InjOn proj s) : #s ≤ (2*d+1)^2 := by
  let G := shadow p.totalDegree p.support v
  have hd' : G.totalDegree ≤ p.totalDegree :=
    cone_degree (fun _ hm => support_deg hm) v _
  have hn : (pderiv i G).totalDegree < p.totalDegree :=
    (degree_derivative hd' i).trans_lt (by have := pos_degree hp; omega)
  rw [← card_image_of_injOn hi]
  apply plane_bezout hp (degree_excludes hg hn) hd (hn.le.trans hd)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hw,he,hv⟩ := hs x hx
  have hx' : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  have ha := derivative_value x (cone p.totalDegree p.support v)
    (cone_homogeneous (fun _ hm => support_deg hm)) hx' i
  rw [hv,Int.cast_zero,planeImage_rat] at ha
  have hb := (mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ hx')
  exact ⟨he,by simpa [shadow,cone_slice] using hb⟩

/-- Uniform in *all* coefficients of the auxiliary curve, even if they vary with X. -/
theorem curve_bound (h : F.IsHomogeneous 3) (K d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X^K) x) →
      Set.InjOn proj s → ∀ p : Curve, Prime p → p.totalDegree ≤ d →
        #(locus proj s p) ≤ X^(K+3) := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop ((d+1)^2),
    eventually_ge_atTop (testCost F K d+1),prime_supply (K+1),
    eventually_ge_atTop ((2*d+1)^2 + (testCost F K d+1)*(9*d))]
      with X hX hx hk hh hb s hs hi p hp hd
  let r := locus proj s p
  have sub : r ⊆ s := locus_sub _ _ _
  have hr (x) (hx : x ∈ r) := hs x (sub hx)
  obtain he|⟨a,ha⟩ := r.eq_empty_or_nonempty
  · change #r ≤ _
    simp [he]
  have hr' (x) (hx : x ∈ r) : eval (proj x) p = 0 := (mem_filter.mp hx).2
  obtain ⟨v,hv,hv',hz⟩ := lift_relation (K := K) hp.ne_zero hX hx hd (s := r)
    (fun x hx => ⟨(hr x hx).small,(hr x hx).last,hr' x hx⟩)
  obtain ⟨i,hg⟩ := derivative_exists (cone_nonzero _ _ _ hv)
    (shadow_value (p := p) (hr a ha).last (hz a ha))
  let P (x : Point) := part (cone p.totalDegree p.support v) (ax i) x = 0
  have hb₁ : #(r.filter P) ≤ (2*d+1)^2 := by
    refine exceptional_card hp hd hg ?_ (hi.mono ((filter_subset _ _).trans sub))
    intro x h'
    obtain ⟨hx,he⟩ := mem_filter.mp h'
    exact ⟨(hr x hx).last,hr' x hx,he⟩
  have hb₂ : #(r.filter fun x => ¬ P x) ≤ (testCost F K d+1)*(9*d*X^(K+2)) := by
    refine regular_card h hd hX hx hk hh hv' i ?_ (hi.mono ((filter_subset _ _).trans sub))
    intro x h'
    obtain ⟨hx,he⟩ := mem_filter.mp h'
    exact ⟨hr x hx,hz x hx,he⟩
  change #r ≤ _
  rw [← card_filter_add_card_filter_not P]
  refine (Nat.add_le_add hb₁ hb₂).trans ?_
  have hpos : 0 < X := by omega
  rw [pow_succ' X (K+2),← mul_assoc (testCost F K d+1)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hb)
  rw [add_mul ((2*d+1)^2)]
  refine Nat.add_le_add ?_ le_rfl
  exact Nat.le_mul_of_pos_right _ (by positivity)

end CubicSurfaces
