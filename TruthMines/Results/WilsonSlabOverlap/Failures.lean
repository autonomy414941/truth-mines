module

public import TruthMines.Results.WilsonSlabOverlap.Agreement

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set

/-- One direction test, and, for each of two copies, one curvature test
and four score tests. -/
abbrev Cause := Option (Bool × Option Position)

def rate (p : ℝ) := p / Fintype.card Cause

def singleRate (N : ℕ) (p : ℝ) := rate p ^ Fintype.card Cause / Fintype.card (FaceIndex N)

structure Tuning (M N : ℕ) (t K r δ p : ℝ) : Prop where
  hM : 0 < M
  hN : 0 < N
  ht : 2 ≤ t
  hK : 0 ≤ K
  hr : 0 ≤ r
  hr' : r ≤ 1/4
  hδ : 0 ≤ δ
  hδ' : δ ≤ 1/2
  hp : 0 ≤ p
  hp' : p ≤ 1
  light : t * (Fintype.card (Tests N) * rowError N r) ≤ 1
  long : (128*K+1)^2 < δ * ((N : ℝ)/2 * level M^2)
  costs : chessCost t r ≤ singleRate N p ^ 6
  noise : 32 * Real.exp (6-K) ≤ rate p ^ Fintype.card Cause
  angle : 24 * Real.exp 6 / M ≤ rate p ^ Fintype.card Cause

variable {n M N : ℕ} {t K r δ p : ℝ}

def pick (b : Bool) (u : Pair n) := if b then secondField u else u.1

def unreliable (o : Plane) (δ : ℝ) (z : Site n) : Set (Pair n) :=
  {u | ¬ reliable o δ z u}

variable [NeZero n]

def failure (o : Plane) (M N : ℕ) (t K r : ℝ) (z : Site n) : Cause → Set (Pair n)
  | none => Prod.fst ⁻¹' unaligned o N M t z
  | some (b,none) => pick b ⁻¹' spoiled o N r z
  | some (b,some v) => pick b ⁻¹' noisy o N t K v z

theorem failed (h : Tuning M N t K r δ p) (hn : 2 ≤ n) (o : Plane) (z : Site n) :
    unreliable o δ z ⊆ ⋃ i, failure o M N t K r z i := by
  rintro ⟨U,W⟩ hb
  by_contra he
  have hx (i) : (U,W) ∉ failure o M N t K r z i := fun hi => he (mem_iUnion.mpr ⟨i,hi⟩)
  exact hb (reliable_at (o:=o) (z:=z) (r:=r) (M:=M) (N:=N) (t:=t) (K:=K)
    hn h.hδ h.hδ' h.hr' (hx (some (false,none))) (hx (some (true,none)))
    (by linarith [h.ht]) h.hK (fun v => hx (some (false,some v)))
    (fun v => hx (some (true,some v))) h.light (hx none) h.long)

theorem pick_law (b : Bool) (n : ℕ) [NeZero n] (t : ℝ) :
    MeasurePreserving (pick b) (replicaLaw n t) (law n t) := by
  cases b
  · exact first_law _ _
  · exact second_law _ _

theorem scaled_rate {ι : Type} [Fintype ι] [Nonempty ι] (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p / Fintype.card ι ≤ 1 := by
  have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α:=ι)
  exact (div_le_self hp hc).trans hp'

theorem column_joint (h : Tuning M N t K r δ p) (hn : 6*N+4 ≤ n)
    (heven : Even n) (o : Plane) :
    Joint (replicaLaw n (t^2)) (separate o) (unreliable o δ) p := by
  have hp := h.hp
  have hq : 0 ≤ rate p := by unfold rate; positivity
  have hq' : rate p ≤ 1 := scaled_rate h.hp h.hp'
  have hq'' := pow_le_one₀ hq hq' (n:=Fintype.card Cause)
  have ht : 1 ≤ t := by linarith [h.ht]
  have he : (Fintype.card Cause : ℝ) * rate p = p := mul_div_cancel₀ _ (by positivity)
  let _ : NeZero N := ⟨h.hN.ne'⟩
  refine Joint.sub (he ▸ ?_) (failed h (by omega) o)
  refine Joint.alternatives (failure o M N t K r) (fun i => ?_) hq hq'
  rcases i with _|⟨b,_|v⟩
  · exact ((unaligned_joint hn o h.hM ht).raise (by positivity) h.angle).pull (first_law _ _)
  · have hf : (Fintype.card (FaceIndex N) : ℝ) * singleRate N p =
        rate p ^ Fintype.card Cause := mul_div_cancel₀ _ (by positivity)
    have hu := spoiled_joint (q:=singleRate N p) o N heven (by omega) h.ht h.hr
      (by unfold singleRate; positivity) (scaled_rate (by positivity) hq'') h.costs
    rw [hf] at hu
    exact hu.pull (pick_law b _ _)
  · exact ((noisy_joint hn o ht h.hK v).raise (by positivity) h.noise).pull (pick_law b _ _)

end TruthMines.Results.WilsonSlabOverlap
