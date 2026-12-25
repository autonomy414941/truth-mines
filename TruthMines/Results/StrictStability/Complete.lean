module

public import TruthMines.Results.StrictStability.Sound

/-! Converse construction with the three reference phases at zero. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

variable {L : Type}

def direct (t : ℕ) : Z := t

def auxTime := coord (fun t => slowStep (digit t))

def toggleState (f : ℕ → L) : ℕ → Bool
  | 0 => false
  | n+1 => toggle (toggleState f n) (decorate f (direct (n+1)).valuation) (digit (direct (n+1)))

def halfTime (f : ℕ → L) := coord (fun t => rateStep (toggleState f (t-1)))

theorem direct_ne {t : ℕ} (ht : 0 < t) : direct t ≠ 0 := by
  unfold direct
  exact_mod_cast ht.ne'

theorem aux_ne {t : ℕ} (ht : 0 < t) : auxTime t ≠ 0 :=
  coord_nonzero _ (by intro i; unfold slowStep; split <;> decide) t ht

theorem half_ne (f : ℕ → L) {t : ℕ} (ht : 0 < t) : halfTime f t ≠ 0 :=
  coord_nonzero _ (by intro i; unfold rateStep; split <;> decide) t ht

theorem spin_rate (f : ℕ → L) :
    Rate base (halfTime f) (fun t => sgn (toggleState f t)) where
  unit t := sgn_sq _
  update t ht i e hi := by
    obtain _|n := t
    · omega
    · have h : Dir i e (direct (n+1)) := by simpa [direct,base] using hi
      rw [toggleState,Nat.succ_sub_one,toggle_val _ _ _ i (by simp [decorate,h.level])]
      simp [base,h.digit_eq]
  walk t := by
    unfold disp halfTime
    rw [coord_succ,Nat.succ_sub_one]
    cases toggleState f t <;> norm_num [rateStep] <;> ring

variable [DecidableEq L]

def witness (f : ℕ → L) (t : ℕ) : Edge L where
  prev := toggleState f (t-1)
  post := toggleState f t
  x := canonical (decorate f) direct auxTime t
  y := canonical (decorate f) auxTime direct t
  z := canonical (decorate f) (halfTime f) auxTime t
  p := canonical (decorate f) auxTime (halfTime f) t

variable {M : ℕ} {R : Rules L} {f : ℕ → L}

omit [DecidableEq L] in
theorem pin_complete (hr : R.Run M f) (t : ℕ) (ht : 0 < t) :
    Pin R (decorate f (direct t).valuation) (2^M ∣ 0+t) (¬2 ∣ 0+t) := by
  have hc := direct_ne ht
  have hv (k : ℕ) : 2^k ∣ 0+t ↔ k ≤ (direct t).valuation := by
    rw [Nat.zero_add,← Near.of_nat_zero]
    exact Near.val hc
  constructor
  · rw [hv]; simp [decorate,hr.marked]
  · intro hn
    have hu : (direct t).valuation=0 := by
      have hh := mt (hv 1).mpr (by simpa using hn)
      omega
    rw [hu]
    exact ⟨rfl,hr.start⟩

theorem witness_permit (hr : R.Run M f) (t : ℕ) (ht : 0 < t) :
    Permit R (witness f t) (2^M ∣ 0+t) (¬ 2 ∣ 0+t) where
  left := pair_complete hr t ht (direct_ne ht) (aux_ne ht)
  right := pair_complete hr t ht (half_ne f ht) (aux_ne ht)
  shared := ⟨rfl,rfl⟩
  half := half_complete hr (spin_rate f) (coord_zero _) t ht
  pin := pin_complete hr t ht
  state := by cases t with
    | zero => omega
    | succ n => rfl

theorem controller_complete (hr : R.Run M f) : (controller R).Runs M := by
  refine ⟨0,witness f,witness_permit hr,fun t _ => ?_,(feed_iff R _).mpr ?_⟩
  · exact rfl
  · intro i j
    have h₀ : traffic (witness f) false false = direct := coord_one
    cases i <;> cases j
    · rw [h₀]; exact canonical_feed _ _ auxTime
    · rw [show (!true) = false by rfl,h₀]; exact canonical_feed _ auxTime _
    · exact canonical_feed _ (halfTime f) auxTime
    · exact canonical_feed _ auxTime (halfTime f)

/-- A fixed controller using only a finite number of paperfolding words
tests arbitrary successor and doubling constraints on an unbounded tape. -/
theorem controller_iff (R : Rules L) (hm : 0 < M) :
    (controller R).Runs M ↔ ∃ f, R.Run M f :=
  ⟨controller_sound hm, fun ⟨_,h⟩ => controller_complete h⟩

end TruthMines.Results.StrictStability
