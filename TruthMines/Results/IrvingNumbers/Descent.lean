module

public import TruthMines.Results.IrvingNumbers.Selection
public import TruthMines.Results.IrvingNumbers.Weights

/-!
# The descent with a moving cutoff

At f available colours we need to handle only charges up to a(f + padding a).
The mass lost at the cutoff and to exceptional pairs is at most twice
the unweighted cardinality divided by 16 D₀ 2^f. To bound that cardinality
we first run one clean step on an independent subset.
-/

@[expose] public section


namespace TruthMines.Results.IrvingNumbers
open Finset
open scoped Classical
noncomputable section

theorem sampling_scale {a : ℕ} (ha : 1 ≤ a) (f : ℕ) :
    16 * cap a 0 * 2^(f+1) ≤ 2^(f+padding a) := by
  have hc : Nat.clog 2 a ≤ a := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hp : padding a ≤ 14*a := by unfold padding; omega
  have hD : 16 * cap a 0 ≤ 1024 * a^3 := by
    unfold cap
    rw [zero_add]
    have h := Nat.mul_le_mul_left (2*a) (Nat.mul_le_mul_left a hp)
    have h₁ : 1 ≤ a^3 := Nat.one_le_pow _ _ ha
    nlinarith
  calc
    _ ≤ 1024 * (2^Nat.clog 2 a)^3 * 2^(f+1) := by
      have hl := Nat.le_pow_clog (by decide : 1 < 2) a
      exact Nat.mul_le_mul_right _ (hD.trans (by gcongr))
    _ = 2^(f+padding a) := by
      rw [show (1024:ℕ) = 2^10 by decide, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      unfold padding; omega

variable {ι : Type} {χ : ℕ → ι} {N a f : ℕ} {S : Finset ℕ}
    {C : Finset ι} {d : ℕ → ℕ} {K : ℝ}

theorem clean_sparse (a : ℕ) (h : ∀ x ∈ S, ∀ y ∈ S, ¬ old χ C x y) :
    Sparse χ a S C (fun _ => 0) := by
  intro T ht
  refine sum_le_sum fun x hx => ?_
  have he : T.filter (old χ C x) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    exact h x (ht hx) y (ht (mem_filter.mp hy).1) (mem_filter.mp hy).2
  simp [deg, he]

theorem start : Bound χ N a 0 (2*(cap a 0 : ℝ)+1) := by
  intro S C d hc _ s hd
  obtain ⟨U, -, hu, hcard⟩ :=
    independent (R := old χ C) (fun x h => lt_irrefl x h.1)
      (D := cap a 0) (fun T ht => s.density hd ht)
  have he : C = ∅ := card_eq_zero.mp hc
  have hle : U.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    rcases lt_trichotomy x y with h|h|h
    · exact (hu x hx y hy ⟨h,by simp [he]⟩).elim
    · exact h
    · exact (hu y hy x hx ⟨h,by simp [he]⟩).elim
  refine (mass_le_card _ _ _).trans ?_
  have hm : S.card ≤ 2*cap a 0 + 1 := hcard.trans (by simpa using Nat.mul_le_mul_right (2*cap a 0+1) hle)
  exact_mod_cast hm

variable [DecidableEq ι]

theorem clean_step (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (ih : Bound χ N a f K) (hk : 0 ≤ K) (hc : C.card = f+1)
    (hn : ∀ x ∈ S, x ≤ N) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ old χ C x y) :
    (S.card:ℝ) ≤ ((f:ℝ)+1)*(a*K) + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp only [card_empty, Nat.cast_zero]; positivity
  let p := S.min' h
  have hp : p ∈ S := S.min'_mem h
  have aux : ∀ x ∈ S.erase p, p < x ∧ χ (x-p) ∈ C ∧ 0 < a*(f+padding a) := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have hl := lt_of_le_of_ne (S.min'_le x hx) (Ne.symm hne)
    exact ⟨hl, Classical.byContradiction fun hn' => hs p hp x hx ⟨hl,hn'⟩, Nat.mul_pos ha (by unfold padding; omega)⟩
  have step := pivot_estimate av ha ih (clean_sparse a hs) hn hp hc (erase_subset p S) aux
  have hle : ((S.erase p).card:ℝ) ≤ ((f:ℝ)+1)*(a*K) := by
    simpa [mass,weight] using step
  have he : ((S.erase p).card:ℝ) + 1 = S.card := by
    exact_mod_cast card_erase_add_one hp
  linarith

theorem size_step (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (ih : Bound χ N a f K) (hk : 0 ≤ K) (hc : C.card = f+1)
    (hn : ∀ x ∈ S, x ≤ N) (s : Sparse χ a S C d) (hd : ∀ x ∈ S, d x ≤ a*(f+1+padding a)) :
    (S.card:ℝ) ≤ (((f:ℝ)+1)*(a*K)+1) * (2*(cap a (f+1):ℝ)+1) := by
  obtain ⟨U, hU, hu, hcard⟩ :=
    independent (R := old χ C) (fun x h => lt_irrefl x h.1)
      (D := cap a (f+1)) (fun T ht => s.density hd ht)
  have h := clean_step av ha ih hk hc (S := U) (fun x hx => hn x (hU hx)) hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  exact_mod_cast hcard

theorem mass_step (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (ih : Bound χ N a f K) (hk : 0 ≤ K) (hc : C.card = f+1)
    (hn : ∀ x ∈ S, x ≤ N) (s : Sparse χ a S C d) (hd : ∀ x ∈ S, d x ≤ a*(f+1+padding a)) :
    mass a d S ≤ ((f:ℝ)+1)*(a*K) + (16 * (cap a 0:ℝ) * 2^(f+1)) * (cap a (f+1):ℝ) +
      2 * S.card / (16 * (cap a 0:ℝ) * 2^(f+1)) := by
  have hcap : 0 < (cap a 0:ℝ) := by unfold cap; positivity
  let q : ℕ := 16 * cap a 0 * 2^(f+1)
  let D := cap a (f+1)
  have hq : 0 < q := by unfold q cap; positivity
  have hD : 0 < D := by unfold D cap; omega
  by_cases h : q*D ≤ S.card
  · obtain ⟨p,hp,hsmall,hold⟩ := early_pivot hq (s.density hd (Subset.refl _)) hD h
    let P := S.filter (· ≤ p)
    let E := S.filter (old χ C p)
    let H := S.filter (fun x => a*(f+padding a) ≤ d x)
    let B := S.filter (fun x => p < x ∧ χ (x-p) ∈ C ∧ d x < a*(f+padding a))
    have cover : S ⊆ B ∪ P ∪ E ∪ H := by
      intro x hx
      simp only [B,P,E,H,mem_union,mem_filter,old,hx,true_and]
      by_cases hl : p < x
      · by_cases hf : χ (x-p) ∈ C <;> simp [hl,hf]; omega
      · simp [not_lt.mp hl]
    have hB := pivot_estimate av ha ih s hn hp hc (B := B) (filter_subset _ _)
      (fun x hx => (mem_filter.mp hx).2)
    have hP : mass a d P ≤ (16 * (cap a 0:ℝ) * 2^(f+1)) * (cap a (f+1):ℝ) :=
      (mass_le_card _ _ _).trans (by exact_mod_cast hsmall)
    have hE : mass a d E ≤ (S.card:ℝ) / (16 * (cap a 0:ℝ) * 2^(f+1)) := by
      refine (mass_le_card _ _ _).trans ((le_div_iff₀ (by positivity)).mpr ?_)
      rw [mul_comm]
      exact_mod_cast hold
    have hH : mass a d H ≤ (S.card:ℝ) / (16 * (cap a 0:ℝ) * 2^(f+1)) := by
      calc
        _ ≤ ∑ _x ∈ H, 1 / (16 * (cap a 0:ℝ) * 2^(f+1)) :=
          sum_le_sum fun _ hx => (weight_tail ha (mem_filter.mp hx).2).trans
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast sampling_scale ha f))
        _ = (H.card:ℝ) / (16 * (cap a 0:ℝ) * 2^(f+1)) := by simp [nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ _ := by
          have hsub : H.card ≤ S.card := card_filter_le S (fun x => a*(f+padding a) ≤ d x)
          gcongr
    have hl := (mass_mono (a := a) (d := d) cover).trans (mass_union _ _ _ _)
    have hl' := mass_union a d (B ∪ P) E
    have hl'' := mass_union a d B P
    rw [mul_div_assoc]
    linarith
  · refine (mass_le_card _ _ _).trans ?_
    have hle : (S.card:ℝ) ≤ (16 * (cap a 0:ℝ) * 2^(f+1)) * (cap a (f+1):ℝ) := by
      exact_mod_cast le_of_not_ge h
    exact hle.trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))

def cost (a n : ℕ) (X : ℝ) :=
  X + (16 * (cap a 0:ℝ) * 2^n) * (cap a n:ℝ) + 2 * ((X+1) * (2*(cap a n:ℝ)+1)) / (16 * (cap a 0:ℝ) * 2^n)

theorem step (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (ih : Bound χ N a f K) (hk : 0 ≤ K) :
    Bound χ N a (f+1) (cost a (f+1) (((f:ℝ)+1)*(a*K))) := by
  intro S C d hc hn s hd
  refine (mass_step av ha ih hk hc hn s hd).trans ?_
  unfold cost
  have hcap : 0 < (cap a 0:ℝ) := by unfold cap; positivity
  have h := size_step av ha ih hk hc hn s hd
  gcongr

end
end TruthMines.Results.IrvingNumbers
