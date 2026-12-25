module

public import TruthMines.Results.SidonNoise.Envelope

/-!
# Scaling an additive noise law by an arbitrary integer block size
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

variable {q k m d : ℕ} {u : ℕ → ℝ} {K D : ℝ} {p : Law (Fin m)}

def offset (z : Fin m × Fin k) := z.1.val*k + z.2.val

theorem offset_lt (z : Fin m × Fin k) : offset z < m*k := by
  have h := Nat.mul_le_mul_right k z.1.isLt
  rw [Nat.succ_mul] at h
  unfold offset
  omega

theorem offset_div (hk : 0 < k) (x : ℕ) (z : Fin m × Fin k) :
    (x + offset z)/k = (x + z.2.val)/k + z.1.val := by
  rw [offset, Nat.add_comm (z.1.val*k), ← Nat.add_assoc, Nat.add_mul_div_right _ _ hk]

def dilation (q m : ℕ) (hk : 0 < k) : Shifts q (q + m*k - 1) (Fin m × Fin k) where
  step := offset
  inj := by
    intro z w h
    have e (v : Fin m × Fin k) : offset v / k = v.1.val := by
      simpa only [zero_add, Nat.div_eq_of_lt v.2.isLt] using offset_div hk 0 v
    have he : z.1 = w.1 := Fin.ext (by rw [← e z, ← e w, h])
    unfold offset at h
    rw [he] at h
    exact Prod.ext he (Fin.ext (Nat.add_left_cancel h))
  bound x z := by have := offset_lt z; omega

theorem offset_rev (x : Fin q) (i : Fin m) (b : Fin k) :
    q + m*k - 1 - 1 - (x.val + offset (i,b)) = x.rev.val + offset (i.rev,b.rev) := by
  have hi : m = i.val + 1 + (m - (i.val + 1)) := by omega
  have he : m*k = i.val*k + k + (m - (i.val+1))*k := by
    calc
      _ = (i.val + 1 + (m - (i.val+1)))*k := congrArg (· * k) hi
      _ = _ := by ring
  simp only [offset, Fin.val_rev]
  omega

variable [NeZero k]

theorem spread_pos (hp : ∀ i, 0 < p.w i) (z : Fin m × Fin k) :
    0 < (sample (Fin k) p).w z := by
  have hk : 0 < k := NeZero.pos k
  simp only [sample, Law.uniform, Fintype.card_fin]
  exact mul_pos (hp _) (by positivity)

theorem spread_entropy (hp : ∀ i, 0 < p.w i) (k : ℕ) [NeZero k] :
    (sample (Fin k) p).entropy = p.entropy + log k := by
  have hk : 0 < k := NeZero.pos k
  have he (i : Fin m) (b : Fin k) : -log ((sample (Fin k) p).w (i,b)) =
      -log (p.w i) + log k := by
    simp only [sample, Law.uniform, Fintype.card_fin]
    rw [log_mul (hp _).ne' (by positivity), log_inv]
    ring
  rw [Law.entropy, sample_mean]
  simp only [he, Law.const]
  rw [Law.add, Law.const]
  rfl

theorem Profile.left_score (h : Profile p u d D K) (x : Fin q) (b : Fin k) :
    0 ≤ p.mean (fun i ↦ log (u ((x.val + offset (i,b))/k))) := by
  simp only [offset_div (NeZero.pos k)]
  exact h.score _

theorem Profile.right_score (h : Profile p u d D K) (x : Fin q) (b : Fin k) :
    0 ≤ p.mean (fun i ↦ log (u ((q + m*k - 1 - 1 - (x.val + offset (i,b)))/k))) := by
  simp only [offset_rev]
  rw [Law.mean, ← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m))]
  simp only [Fin.revPerm_apply, Fin.rev_rev, h.symmetric]
  exact h.left_score x.rev b.rev

theorem Profile.budget (h : Profile p u d D K) (hq : 1 ≤ q)
    (hl : 2*d*k ≤ q + m*k - 1) (hu : 0 < (q:ℝ) - 1 + K*k) :
    Budget (dilation q m (NeZero.pos k)) (sample (Fin k) p)
      (envelope u k (q + m*k - 1)) ((q:ℝ) - 1 + K*k) := by
  refine ⟨fun _ ↦ mul_pos (h.pos _) (h.pos _), h.budget_sum hq (NeZero.pos k) hl, hu, ?_⟩
  intro x
  rw [sample_swap]
  apply Law.le_mean
  intro b _
  simp only [envelope, dilation, log_mul (h.pos _).ne' (h.pos _).ne']
  rw [Law.add]
  exact add_nonneg (h.left_score x b) (h.right_score x b)

/-- Available effective noise size D and boundary cost K. -/
def Available (q : ℕ) (D K : ℝ) : Prop :=
  0 < D ∧ ∃ (m k L : ℕ) (s : Shifts q L (Fin m × Fin k)) (p : Law (Fin m × Fin k))
    (u : ℕ → ℝ), (∀ i, 0 < p.w i) ∧ log D ≤ p.entropy ∧ Budget s p u ((q:ℝ)-1+K)

omit [NeZero k] in
theorem Profile.available (h : Profile p u d D K) (hq : 1 ≤ q) (hk : 0 < k)
    (hl : 2*d*k ≤ q + m*k - 1) (hu : 0 < (q:ℝ) - 1 + K*k) :
    Available q (D*k) (K*k) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  have hd := h.dpos
  refine ⟨mul_pos hd (by positivity), m,k,_,_,_,_,spread_pos h.positive,?_,h.budget hq hl hu⟩
  rw [spread_entropy h.positive, log_mul hd.ne' (by positivity)]
  exact add_le_add_left h.entropy _

end TruthMines.Results.SidonNoise
