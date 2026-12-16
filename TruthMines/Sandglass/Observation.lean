module

public import TruthMines.Sandglass.Law

/-!
# Entropy of a finite observation

A comparison of two encodings gives the diminishing returns
inequality for revealing a further variable after conditioning.
Fiber sums use the original sample space, so identities between
partitions need no choice of labels.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

namespace Law

variable (p : Law Ω)

def cell (f : Ω → Γ) (x : Γ) : ℝ := ∑ a with f a = x, p.w a

theorem cell_nonneg (f : Ω → Γ) (x : Γ) : 0 ≤ p.cell f x :=
  sum_nonneg fun a _ ↦ p.nonneg a

theorem cell_pos (f : Ω → Γ) {a : Ω} (ha : 0 < p.w a) : 0 < p.cell f (f a) :=
  lt_of_lt_of_le ha (single_le_sum (fun i _ ↦ p.nonneg i) (by simp))

theorem on_cell (f : Ω → Γ) {x : Γ} (h : 0 < p.cell f x) :
    ∃ a, 0 < p.w a ∧ f a = x := by
  by_contra! h'
  have he : p.cell f x = 0 := by
    apply sum_eq_zero
    intro a ha
    by_contra hne
    exact h' a (lt_of_le_of_ne (p.nonneg a) (Ne.symm hne)) (mem_filter.mp ha).2
  exact h.ne' he

def info (f : Ω → Γ) : ℝ := p.mean (fun a ↦ -log (p.cell f (f a)))

theorem info_eq (f : Ω → Γ) (g : Ω → Δ)
    (h : ∀ a b, f a = f b ↔ g a = g b) : p.info f = p.info g := by
  unfold info
  apply p.congr
  intro a _
  have ht : univ.filter (fun b ↦ f b = f a) = univ.filter (fun b ↦ g b = g a) := by
    ext b
    simp [h]
  simp only [cell,ht]

theorem info_injective (f : Ω → Γ) (h : Function.Injective f) : p.info f = p.entropy := by
  have he (a : Ω) : p.cell f (f a) = p.w a := by
    simp [cell,h.eq_iff,sum_filter]
  simp only [info,he,entropy]

@[simp] theorem info_const (c : Γ) : p.info (fun _ ↦ c) = 0 := by
  simp [info,cell,p.total]

variable [Fintype Γ]

def observe (f : Ω → Γ) : Law Γ where
  w := p.cell f
  nonneg := p.cell_nonneg f
  total := (sum_fiberwise univ f p.w).trans p.total

theorem mean_observe (f : Ω → Γ) (g : Γ → ℝ) :
    (p.observe f).mean g = p.mean (fun a ↦ g (f a)) := by
  unfold mean
  rw [← sum_fiberwise univ f (fun a ↦ p.w a * g (f a))]
  apply sum_congr rfl
  intro i _
  simp only [observe,cell,sum_mul]
  exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]

theorem code (f : Ω → Γ) (q : Γ → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i ≤ 1)
    (hp : ∀ a, 0 < p.w a → 0 < q (f a)) :
    p.info f ≤ p.mean (fun a ↦ -log (q (f a))) := by
  have hh := (p.observe f).gibbs q hq hs (by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := p.on_cell f hi
    exact hp a ha)
  rw [entropy,mean_observe,mean_observe] at hh
  exact hh

variable [Fintype Δ]

def join (f : Ω → Γ) (g : Ω → Δ) : Ω → Γ × Δ := fun i ↦ (f i,g i)

theorem code_cond (f : Ω → Γ) (g : Ω → Δ) (q : Γ → Δ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i, ∑ j, q i j ≤ 1)
    (hp : ∀ a, 0 < p.w a → 0 < q (f a) (g a)) :
    p.info (join f g) ≤ p.info f + p.mean (fun a ↦ -log (q (f a) (g a))) := by
  have hh := p.code (join f g) (fun z ↦ p.cell f z.1 * q z.1 z.2)
    (fun z ↦ mul_nonneg (p.cell_nonneg f _) (hq _ _)) (by
      rw [Fintype.sum_prod_type]
      refine le_trans ?_ (p.observe f).total.le
      exact sum_le_sum fun i _ ↦ by
        dsimp only
        rw [← mul_sum]
        exact mul_le_of_le_one_right (p.cell_nonneg ..) (hs i))
    (fun a ha ↦ mul_pos (p.cell_pos f ha) (hp a ha))
  refine hh.trans_eq ?_
  rw [info,← p.add]
  apply p.congr
  intro a ha
  simp only [join,log_mul (p.cell_pos f ha).ne' (hp a ha).ne',neg_add]

theorem subadd (f : Ω → Γ) (g : Ω → Δ) :
    p.info (join f g) ≤ p.info f + p.info g :=
  p.code_cond f g (fun _ ↦ p.cell g) (fun _ ↦ p.cell_nonneg _) (fun _ ↦ (p.observe g).total.le)
    (fun _ ↦ p.cell_pos g)

omit [Fintype Γ] in
theorem marginal (f : Ω → Γ) (g : Ω → Δ) (i : Γ) :
    (∑ j, p.cell (join f g) (i,j)) = p.cell f i := by
  have he (j : Δ) :
      p.cell (join f g) (i,j) = ∑ a ∈ (univ.filter fun a ↦ f a = i) with g a = j, p.w a := by
    simp [cell,filter_filter,join]
  simp_rw [he]
  exact sum_fiberwise _ _ _

theorem marginal_gain {Λ : Type} [Fintype Λ] (f : Ω → Γ) (g : Ω → Δ) (k : Γ → Λ) :
    p.info (join f g) - p.info f ≤ p.info (join (k ∘ f) g) - p.info (k ∘ f) := by
  let l := k ∘ f
  let q := fun i j ↦ p.cell (join l g) (k i,j) / p.cell l (k i)
  have hh := p.code_cond f g q (fun i j ↦ div_nonneg (p.cell_nonneg ..) (p.cell_nonneg ..))
    (fun i ↦ by
      unfold q
      simp only [div_eq_mul_inv,← sum_mul,p.marginal]
      rcases (p.cell_nonneg l (k i)).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [mul_inv_cancel₀ hp.ne'])
    (fun a ha ↦ div_pos (p.cell_pos (join l g) ha) (p.cell_pos l ha))
  have he : p.mean (fun a ↦ -log (q (f a) (g a))) = p.info (join l g) - p.info l := by
    rw [info,info,← p.sub]
    apply p.congr
    intro a ha
    change -log (p.cell (join l g) (join l g a) / p.cell l (l a)) = _
    rw [log_div (p.cell_pos _ ha).ne' (p.cell_pos _ ha).ne']
    ring
  rw [he] at hh
  exact sub_le_iff_le_add'.mpr hh

end Law

end TruthMines.Sandglass
