module

public import TruthMines.Results.DeligneEulerSums.Symbol
import Mathlib.Tactic.NoncommRing

/-!
# The cost of the inertia correction

For a character-one element, the substitution fixes the first letter
and conjugates the second. Its error on a word therefore inherits the
integrality factor of the conjugator as well as its weight and depth.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence.Curves Series
open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman Actor

variable {f g : Series₂} {a b : ℂ} {n m d e : ℕ}

namespace Layer

theorem word (u : List Bool) : Layer u.length (u.count true) 1 (W u) where
  ord := orderGE_W u
  shallow w _ hd := by
    have hu : u ≠ w := by rintro rfl; omega
    simp [hu]
  integral w _ _ := by
    rw [W_apply]
    split
    · exact .self _
    · exact .zero _

theorem cancel (hg : aug g = 1) (hf : Layer n d a (g*f)) : Layer n d a f := by
  have ho : f.OrderGE n := high_iff.mp (High.cancel hg (high_iff.mpr hf.ord))
  have hl : (1-g).OrderGE 1 := orderGE_one.mpr (by simp [hg])
  apply hf.congr
  rw [← one_mul f, ← mul_assoc, mul_one, ← sub_mul, Nat.add_comm]
  exact hl.mul ho

theorem weighted (hf : Layer n d a f) (z : ℂ) (hm : m ≤ n) (he : m = n → e ≤ d)
    (hz : m = n → e = d → Multiple b z) : Layer m e (a*b) (z • f) := by
  rcases hm.lt_or_eq with h | rfl
  · exact of_order _ _ ((hf.ord.mono h).smul _)
  rcases (he rfl).lt_or_eq with h | rfl
  · refine ⟨hf.ord.smul _, ?_, ?_⟩
    · intro w hw hd; rw [Series.smul_apply, hf.shallow w hw (by omega), smul_zero]
    · intro w hw hd; rw [Series.smul_apply, hf.shallow w hw (by omega), smul_zero]; exact .zero _
  exact hf.smul (hz rfl rfl)

theorem changeBound {F : Change ℂ} (_hF : Aug F)
    (h : ∀ i, Layer (n+1) (d+[i].count true) a (F (X i) - X i))
    (hn : 0 < n) (v : List Bool) :
    Layer (n+v.length) (d+v.count true) a (F (W v) - W v) := by
  induction v with
  | nil => simp only [W_nil, map_one, sub_self]; exact zero _ _ _
  | cons i v ih =>
    have li : Layer 1 ([i].count true) 1 (F (X i)) :=
      (word [i]).congr ((h i).ord.mono (by simp; omega))
    rw [W_cons, map_mul, show F (X i)*F (W v)-X i*W v =
      (F (X i)-X i)*W v + F (X i)*(F (W v)-W v) by noncomm_ring]
    rw [List.length_cons, show (i::v).count true = [i].count true + v.count true from
      List.count_append (l₁ := [i]) (l₂ := v)]
    apply Layer.add
    · simpa only [mul_one, add_assoc, add_comm, add_left_comm] using (h i).mul (word v)
    · simpa only [one_mul, add_assoc, add_comm, add_left_comm] using li.mul ih

private theorem finiteSum (F : Change ℂ) (hF : Aug F) (w : List Bool) (f : Series₂) :
    F f w = ∑ v : Word Bool w.length, f v • F (W v) w := by
  erw [hF.eq, subst_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  exact congrArg (fun s : Series₂ => s w) (Series.subst_W (fun i => F (X i)) hF v.val).symm

theorem substitution {F : Change ℂ} (hF : Aug F)
    (h : ∀ i, Layer (n+1) (d+[i].count true) a (F (X i) - X i))
    (hn : 0 < n) (hf : Layer m e b f) :
    Layer (n+m) (d+e) (a*b) (F f - f) := by
  let T (k : ℕ) := ∑ v : Word Bool k, f v • (F (W v) - W v)
  have ht (k : ℕ) : Layer (n+m) (d+e) (a*b) (T k) := by
    apply Layer.sum
    intro v _
    by_cases hz : f v.val = 0
    · rw [hz, zero_smul]; exact zero _ _ _
    have hl : m ≤ v.val.length := not_lt.mp (fun h => hz (hf.ord _ h))
    exact (changeBound hF h hn v.val).weighted _ (by omega)
      (fun he => by
        have hd : e ≤ v.val.count true := not_lt.mp (fun h => hz (hf.shallow _ (by omega) h))
        omega)
      (fun he hd => hf.integral _ (by omega) (by omega))
  have eq (w : List Bool) : (F f - f) w = T w.length w := by
    have idF := finiteSum (AlgHom.id ℂ _) aug_id w f
    change f w = ∑ v : Word Bool w.length, f v • (W v.val : Series₂) w at idF
    simp only [T, Series.sum_apply, Series.smul_apply, Series.sub_apply, smul_sub, Finset.sum_sub_distrib]
    rw [finiteSum F hF w f, idF]
  refine ⟨fun w hw => ?_, fun w hw hd => ?_, fun w hw hd => ?_⟩
  · rw [eq]; exact (ht _).ord _ hw
  · rw [eq]; exact (ht _).shallow _ hw hd
  · rw [eq]; exact (ht _).integral _ hw hd

variable {A : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {s : Γ}

theorem inertia (hs : r.χ s = 1) (h : Layer n d a (r.Δ r.ι s))
    (hn : 0 < n) (hf : Layer m e b f) :
    Layer (n+m) (d+e) (a*b) (r.act r.ι s f - f) := by
  refine substitution (r.augAct _ _) (fun i => ?_) hn hf
  have q := r.inertia_one r.ι hs
  cases i with
  | false =>
    have e := q.1
    rw [map_add, map_one, add_right_inj] at e
    rw [e, sub_self]
    exact zero _ _ _
  | true =>
    have e := q.2
    rw [map_add, map_one] at e
    apply cancel (g := 1 + r.Δ r.ι s) (by simp)
    rw [show (1 + r.Δ r.ι s) * (r.act r.ι s (X true) - X true) =
      (1 + r.Δ r.ι s) * (1 + r.act r.ι s (X true)) - (1 + r.Δ r.ι s) -
      (1 + r.Δ r.ι s) * X true by noncomm_ring, e,
      show (1 + X true) * (1 + r.Δ r.ι s) - (1 + r.Δ r.ι s) -
      (1 + r.Δ r.ι s)*X true = X true * r.Δ r.ι s - r.Δ r.ι s * X true by noncomm_ring]
    apply Layer.sub
    · simpa [W_singleton, add_comm] using (word [true]).mul h
    · simpa [W_singleton] using h.mul (word [true])

end Layer

end TruthMines.Results.DeligneEulerSums
