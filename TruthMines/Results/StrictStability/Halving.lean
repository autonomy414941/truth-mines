module

public import TruthMines.Results.StrictStability.Tapes

/-! Synchronizing the origin after a change of speed. Alternation on one
coordinate detects any failure of alignment, however deep the failure. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

variable {L : Type}

def halfCheck (R : Rules L) (x y : Lab L) : Prop :=
  x.1.val%2=0 → y.1.val%2=x.1.val/2 ∧ R.twice y.2 x.2

variable {A C : Clock} {w d : ℕ → Z} {x y : ℕ → Face (Lab L)} {R : Rules L}
  {a : ℕ → Lab L}

theorem even_exists (A : Clock) (i : ℕ) : ∃ t : ℕ, 0 < t ∧ Level (2*i) (t-A.origin) := by
  obtain ⟨t,ht,hu⟩ := Near.exists_nat (2*i+1) (A.origin+2^(2*i))
  exact ⟨t,ht,by simpa [Near,Level,sub_add_eq_sub_sub] using hu⟩

theorem align (h : Rate A w d) (hx : Tape A (fun n => n) x a) (hy : Tape C w y a)
    (hc : ∀ i, (a i).1 = color i)
    (ht : ∀ t, 0 < t → halfCheck R (x t).label (y t).label)
    (k n : ℕ) (hn : Near (2*k) n A.origin) : Near k (w n) C.origin := by
  by_contra hb
  have hw : w n-C.origin ≠ 0 := fun hg =>
    hb (by rw [sub_eq_zero.mp hg])
  obtain ⟨j,e,hj⟩ := Dir.exists_dir hw
  have hjk : j < k := by
    by_contra! hle
    exact hb (Near.zero.mp (hj.close.lower hle))
  have force (i : ℕ) (hi : k ≤ i) : j%2 = i%2 := by
    obtain ⟨t,ht',hu⟩ := even_exists A i
    obtain ⟨_,hg⟩ := hu.dir
    have hu' : Near (2*k) t A.origin := Near.zero.mp (hg.close.lower (by omega))
    have hnear := h.coarse hn hu'
    have hv : Level j (w t-C.origin) :=
      Level.move hj.odd ((hnear.lower (show j+1 ≤ k by omega)).sub_right _)
    have hcheck := ht t ht'
    rw [hx.atLevel ht' hu,hy.atLevel ht' hv] at hcheck
    simp only [halfCheck,hc,color] at hcheck
    have hu'' := (hcheck (by omega)).1
    omega
  have h₁ := force k le_rfl
  have h₂ := force (k+1) (by omega)
  omega

theorem halve (h : Rate A w d) (hx : Tape A (fun n => n) x a) (hy : Tape C w y a)
    (hc : ∀ i, (a i).1 = color i)
    (ht : ∀ t, 0 < t → halfCheck R (x t).label (y t).label) :
    ∀ i, R.twice (a i).2 (a (2*i)).2 := by
  intro i
  obtain ⟨t,ht',hu⟩ := even_exists A i
  have hv := h.half C.origin (align h hx hy hc ht) hu
  have hcheck := ht t ht'
  rw [hx.atLevel ht' hu,hy.atLevel ht' hv] at hcheck
  exact (hcheck (by rw [hc]; simp only [color]; omega)).2

theorem zero_sync (h : Rate base w d) (hw : w 0 = 0)
    (k n : ℕ) (hn : Near (2*k) n base.origin) : Near k (w n) base.origin := by
  simpa [base,hw] using h.coarse (n := 0) (by simp [Near,base]) hn

theorem half_complete {f : ℕ → L} {M : ℕ} (hr : R.Run M f)
    (h : Rate base w d) (hw : w 0=0) (t : ℕ) (ht : 0 < t) :
    halfCheck R (decorate f (t : Z).valuation) (decorate f (w t).valuation) := by
  intro he
  simp only [decorate,color] at he
  obtain ⟨i,hi⟩ : ∃ i, (t:Z).valuation=2*i := ⟨(t:Z).valuation/2, by omega⟩
  have hl : Level (2*i) (t-base.origin) := by
    simpa [base,hi] using has_level (x := t) (by exact_mod_cast ht.ne')
  have hw' : (w t).valuation = i := by
    simpa [base] using (h.half base.origin (zero_sync h hw) hl).val_eq
  rw [hi,hw']
  exact ⟨by simp only [decorate,color]; omega,hr.twice _⟩

end TruthMines.Results.StrictStability
