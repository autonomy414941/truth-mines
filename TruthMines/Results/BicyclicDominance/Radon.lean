module

public import TruthMines.Results.BicyclicDominance.Affine

/-!
# The sharp first-square test via the finite Radon transform
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

/-- Independent constants in every direction and independent slopes
in the kernels of the residual pencil. -/
private abbrev Data (A H : Mat p s) :=
  (Dir p → Fiber p s) × (∀ l : Dir p, { v : Fiber p s // pencil A H l *ᵥ v = 0 })

private theorem count_data (A H : Mat p s) :
    Nat.card (Data A H) = p^(s*(p+1)) * defect A H := by
  have hd : Nat.card (Dir p) = p+1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
  rw [Nat.card_prod, Nat.card_fun, hd, Nat.card_fun, Nat.card_fin,
    Nat.card_zmod, ← pow_mul, Nat.card_pi, defect]

private theorem read_line (A H : Mat p s) (hp : 3 ≤ p) :
    ∃ t : Data A H → FirstSquare p s, ∀ a l, ∃ f : Plane p → Vectors p s,
      scan l (t a) = layer f ∧ ∀ x, red (f x) = a.1 l + line l x • (a.2 l).val := by
  choose F hz hf using fun (a : Data A H) l ↦ balanced hp (a.1 l) (a.2 l).val
  refine ⟨fun a ↦ ∑ l, pack (flattenVec ∘ F a l ∘ line l), ?_⟩
  intro a l
  refine ⟨F a l ∘ line l, ?_, fun x ↦ hf a l (line l x)⟩
  have hz' (u : Dir p) : ∑ z, (flattenVec ∘ F a u) z = 0 := by
    simp only [Function.comp_apply, ← map_sum, hz, map_zero]
  rw [map_sum, sum_eq_single l]
  · rw [← Function.comp_assoc, scan_pack _ _ _ (hz' l), ite_eq_left rfl]
    rfl
  · intro u _ hu
    rw [← Function.comp_assoc, scan_pack _ _ _ (hz' u), ite_eq_right hu]
  · exact fun h ↦ False.elim (h (mem_univ _))

private theorem separate {w v w' v' : Fiber p s} {l : Dir p}
    (f g : Plane p → Vectors p s)
    (hf : ∀ x, red (f x) = w + line l x • v) (hg : ∀ x, red (g x) = w' + line l x • v')
    (he : layer f = layer g) : w = w' ∧ v = v' := by
  have h (x : Plane p) : red ((f-g) x) = w-w' + line l x • (v-v') := by
    rw [Pi.sub_apply, map_sub, hf, hg, smul_sub]
    abel
  obtain ⟨a,b⟩ := affine_detect h (by rw [map_sub, he, sub_self])
  exact ⟨sub_eq_zero.mp a, sub_eq_zero.mp b⟩

theorem gap {d : ℕ} (hp : 3 ≤ p) (A H C : Mat p s) (E : Fin d → Mat p s) :
    p^(s*(p+1)) * defect A H ≤ size A H C E 1 1 2 := by
  let N : FirstSquare p s →+ (Dir p → FirstSquare p s) :=
    AddMonoidHom.pi fun l ↦ scan l
  obtain ⟨t,ht⟩ := read_line A H hp
  rw [← count_data, size_ker]
  apply detected (operator A H C E 1 1 2) N _ t
  · intro a b he
    have h (l : Dir p) : a.1 l = b.1 l ∧ (a.2 l).val = (b.2 l).val := by
      obtain ⟨f,hf,hx⟩ := ht a l
      obtain ⟨g,hg,hy⟩ := ht b l
      apply separate f g hx hy
      rw [← hf, ← hg]
      exact congrFun he l
    exact Prod.ext (funext fun l ↦ (h l).1) (funext fun l ↦ Subtype.ext (h l).2)
  · intro a
    funext l
    obtain ⟨f,hf,hx⟩ := ht a l
    change scan l (operator A H C E 1 1 2 (t a)) = 0
    rw [commute_on (scan_comm A H C E l), hf]
    exact affine_solution A H C E hx (a.2 l).property
  · intro x hx
    funext l
    have hh : scan l x = 0 := congrFun hx l
    change scan l (operator A H C E 1 1 2 x) = 0
    rw [commute_on (scan_comm A H C E l), hh, map_zero]

end TruthMines.Results.BicyclicDominance
