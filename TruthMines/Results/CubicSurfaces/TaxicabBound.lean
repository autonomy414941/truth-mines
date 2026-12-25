module

public import TruthMines.Results.CubicSurfaces.Content
import Mathlib.Analysis.PSeries

@[expose] public section

/-! # The optimal upper exponent for nontrivial sums of two cubes -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace TruthMines.Results.CubicSurfaces

variable {s : Finset Point} {B g : ℕ} {ε : ℝ}

lemma separated_reduced (hs : ∀ x ∈ s, Taxicab x) (hg : 0 < g)
    (hd : ∀ x ∈ s, content x = g) : Separated (s.image (reduce g)) := by
  intro u hu v hv hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨c,hc⟩ := hr
  apply congrArg (reduce g)
  refine same_ray (hs _ hx) (hs _ hy) ((hd x hx).trans (hd y hy).symm)
    (by rwa [hd y hy]) ⟨c,fun i => ?_⟩
  rw [← undo (hd x hx) i,← undo (hd y hy) i,Int.cast_mul,Int.cast_mul,hc]
  ring

lemma scale_card (hd : ∀ x ∈ s, content x = g) :
    #(s.image (reduce g)) = #s := by
  apply card_image_iff.mpr
  intro x hx y hy he
  ext i
  rw [← undo (hd x hx) i,← undo (hd y hy) i,he]

/-- Every solution is counted, with ordered entries and arbitrary common factor. -/
theorem equal_sums_of_cubes_proof (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point,
      (∀ x ∈ s, Taxicab x ∧ Small B x) → (#s : ℝ) ≤ C * (B:ℝ)^(1+ε) := by
  obtain ⟨A,hA,h⟩ := manin_upper_proof fermat_homogeneous fermat_smooth hε
  let f (g : ℕ) := ((g:ℝ)^(1+ε))⁻¹
  have hf : Summable f := summable_nat_rpow_inv.mpr (by linarith)
  have hn (g) : 0 ≤ f g := by unfold f; positivity
  have ht : 0 < ∑' g, f g := lt_of_lt_of_le (by simp [f] : 0 < f 1)
    (hf.le_tsum 1 fun i _ => hn i)
  refine ⟨A*(∑' g, f g),mul_pos hA ht,?_⟩
  intro B hB s hs
  have hm : Set.MapsTo content (↑s) (↑(Icc 1 B)) := fun x hx =>
    mem_Icc.mpr ((hs x hx).1.content_bounds (hs x hx).2)
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf.sum_le_tsum (Icc 1 B) (fun g _ => hn g))
    (by positivity : 0 ≤ A * (B:ℝ)^(1+ε)))
  rw [mul_sum]
  refine sum_le_sum fun g hg => ?_
  let t := s.filter (fun x => content x = g)
  have hp : 0 < g := (mem_Icc.mp hg).1
  have hd (x) (hx : x ∈ t) := (mem_filter.mp hx).2
  have hh (x) (hx : x ∈ t) := hs x (mem_filter.mp hx).1
  have hi := separated_reduced (s := t) (fun x hx => (hh x hx).1) hp hd
  have hu : ∀ x ∈ t.image (reduce g),
      x ≠ 0 ∧ Small (B/g) x ∧ eval x fermat = 0 ∧ OffLines fermat x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hr := (hh y hy).1.reduced (hd y hy)
    exact ⟨fun he => (hr.pos 0).ne' (congrFun he _),reduced_small (hd y hy) hp
      (hh y hy).2,hr.on_surface,hr.off⟩
  have he := h (B/g) (Nat.div_pos (mem_Icc.mp hg).2 hp) _ hi hu
  rw [scale_card hd] at he
  refine he.trans ?_
  unfold f
  rw [mul_assoc,← div_eq_mul_inv,← Real.div_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le
    (by positivity)) hA.le

end TruthMines.Results.CubicSurfaces
