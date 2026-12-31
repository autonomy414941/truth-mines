module

public import TruthMines.Results.CircularTrace.Isolate
public import TruthMines.Results.CircularTrace.CutSum

/-!
# Detecting one linear representative in a rotation sum
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

def multiplicity (x u : Bits) := ((range x.length).filter fun i => x.rotate i = u).card

lemma cuts_single (h : ∀ v ∈ orbit x, v ≠ u → f v = 0) :
    cuts f x = multiplicity x u * f u := by
  calc
    _ = ∑ i ∈ range x.length, if x.rotate i = u then f u else 0 := by
      refine sum_congr rfl fun i hi => ?_
      split
      · next he => rw [he]
      · next he => exact h _ (mem_image_of_mem _ hi) he
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,multiplicity]

lemma mult_pos (hu : u ∈ orbit x) : 1 ≤ (multiplicity x u:ℝ) := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hu
  have hh : 0 < multiplicity x u := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  exact_mod_cast hh

lemma mult_zero (hu : u ∉ orbit y) : multiplicity y u = 0 := by
  rw [multiplicity,card_eq_zero,filter_eq_empty_iff]
  exact fun i hi he => hu (mem_image.mpr ⟨i,hi,he⟩)

lemma orbit_gap (hx : u ∈ orbit x) (hy : u ∉ orbit y)
    (h : ∀ v ∈ representatives x y, v ≠ u → f v = 0) :
    ‖f u‖ ≤ ‖cuts f x-cuts f y‖ := by
  rw [cuts_single (u := u) (fun v hv => h v (mem_union_left _ hv)),
    cuts_single (u := u) (fun v hv => h v (mem_union_right _ hv)),mult_zero hy,
    Nat.cast_zero,zero_mul,sub_zero,norm_mul,Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (mult_pos hx)

lemma detect (hx : 0 < x.length) (hy : 0 < y.length) (hne : ¬List.IsRotated x y)
    (hu : u ∈ representatives x y)
    (h : ∀ v ∈ representatives x y, v ≠ u → f v = 0) :
    ‖f u‖ ≤ ‖cuts f x-cuts f y‖ := by
  have he (h₁ : u ∈ orbit x) (h₂ : u ∈ orbit y) : False :=
    hne (((mem_orbit_iff hx).mp h₁).trans ((mem_orbit_iff hy).mp h₂).symm)
  rcases mem_union.mp hu with h₁|h₂
  · exact orbit_gap h₁ (he h₁) h
  rw [norm_sub_rev]
  exact orbit_gap h₂ (fun hx => he hx h₂) (by rwa [representatives,union_comm])

lemma Plan.prefix_gap (h : Plan p n R M S) (hx : x.length = n) (hy : y.length = n)
    (hne : ¬List.IsRotated x y) (hu : u ∈ representatives x y)
    (ht : (starts (representatives x y) m u).card ≤ M) :
    ∃ (w : Bits) (f : Signal), w.length ≤ m ∧
      (∀ v : Bits, v.length ≤ n → ‖f v‖ ≤ exp (expense M S)) ∧
      exp (-(3*expense M S)) ≤ ‖cuts (pull 0 w (score p f)) x - cuts (pull 0 w (score p f)) y‖ := by
  have hn := h.spos
  obtain ⟨f,hf,hf',hg⟩ := h.isolate_at hn hx hy hu ht
  have hl := rep_length hn hx hy hu
  have hw (v : Bits) (hv : v ∈ representatives x y) :
      pull 0 (u.take m) (score p f) v =
        if v.take m = u.take m then score p f (v.drop m) else 0 := by
    rw [pull_zero,List.length_take,hl]
    rcases le_total m n with he|he
    · rw [Nat.min_eq_left he]
    have hv' := rep_length hn hx hy hv
    rw [Nat.min_eq_right he,List.take_of_length_le hv'.le,
      List.take_of_length_le (hv'.le.trans he),List.drop_eq_nil_of_le hv'.le,
      List.drop_eq_nil_of_le (hv'.le.trans he)]
  refine ⟨u.take m,f,by simp,hf,le_trans ?_ (detect (by omega) (by omega) hne hu ?_)⟩
  · rw [hw _ hu,ite_eq_left rfl]
    exact hg
  intro v hv hvu
  rw [hw v hv]
  split
  · next he => exact hf' v hv hvu he
  rfl

end

end TruthMines.Results.CircularTrace
