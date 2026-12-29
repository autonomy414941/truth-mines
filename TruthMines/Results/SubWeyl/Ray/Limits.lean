module

public import TruthMines.Results.SubWeyl.Ray.Mix
public import TruthMines.Results.SubWeyl.Uniform

/-!
# Simultaneous limiting sizes

The logarithmic scale contains the index and both frequencies. For
the lower exponent of the sum of two positive quantities it suffices
to retain its larger term.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight

variable {L : Scale} {B : ℕ → Frame} {c : Sequence} {p q : ℕ → ℝ}

def full (c : Coeff) (p q : ℝ) := Q c.modl * conductor p q

theorem full_ge (c : Coeff) (p q : ℝ) : 1 ≤ full c p q :=
  one_le_mul_of_one_le_of_one_le (Q_ge _) (conductor_ge _ _)

def allowanceFactor (w : Word) (ε : ℝ) (I : NonzeroIdeal) (V : ℝ) :=
  (√(Q I) + (Q I*V)^w.pair.central) * (Q I*V)^ε

theorem factor_pos (w : Word) (ε : ℝ) (I : NonzeroIdeal) {V : ℝ} (hv : 0 < V) :
    0 < allowanceFactor w ε I V := by
  have := Q_pos I
  unfold allowanceFactor
  positivity

theorem sizes (hp : ∀ i, 1 ≤ (B i).vol)
    (he : ∀ i, L.X 1 i = (i+1:ℝ)*(B i).vol*full (c i) (p i) (q i)) :
    ∃ j m b u v, 0 ≤ j ∧ 0 ≤ m ∧ 0 ≤ b ∧ 0 ≤ u ∧ 0 ≤ v ∧ j+m+(b+u+v) = 1 ∧
      L.Size (fun i => (i+1:ℝ)) j ∧ L.Size (volume B) m ∧ L.Size (level c) b ∧
      L.Size (frequency p) u ∧ L.Size (frequency q) v := by
  have hf : ∀ i, 1 ≤ frequency p i :=
    fun i => by unfold frequency; linarith [abs_nonneg (p i)]
  have hg : ∀ i, 1 ≤ frequency q i :=
    fun i => by unfold frequency; linarith [abs_nonneg (q i)]
  have hd : ∀ i : ℕ, 1 ≤ (i+1 : ℝ) := fun i => by simp
  have hb : ∀ i : ℕ, 1 ≤ (i+1:ℝ)*(B i).vol := fun i =>
    one_le_mul_of_one_le_of_one_le (hd i) (hp i)
  have hx (i : ℕ) : (i+1:ℝ)*(B i).vol ≤ L.X 1 i := by
    rw [he]
    exact le_mul_of_one_le_right (zero_le_one.trans (hb i)) (full_ge _ _ _)
  have hy (i) : full (c i) (p i) (q i) ≤ L.X 1 i := by
    rw [he]
    exact le_mul_of_one_le_left (zero_le_one.trans (full_ge _ _ _)) (hb i)
  obtain ⟨j,hj,sj⟩ := L.bounded_log (g := fun i => (i+1:ℝ)) (Eventually.of_forall fun i =>
    ⟨hd i,(le_mul_of_one_le_right (by positivity) (hp i)).trans (hx i)⟩)
  obtain ⟨m,hm,sm⟩ := L.bounded_log (g := volume B) (Eventually.of_forall fun i =>
    ⟨hp i,(le_mul_of_one_le_left (B i).nonneg (hd i)).trans (hx i)⟩)
  obtain ⟨b,hb',sb⟩ := L.bounded_log (g := level c) (Eventually.of_forall fun i =>
    ⟨Q_ge _,(le_mul_of_one_le_right (Q_pos _).le (conductor_ge _ _)).trans (hy i)⟩)
  have ht : ∀ i, frequency p i * frequency q i ≤ L.X 1 i := fun i =>
    (le_mul_of_one_le_left (conductor_pos _ _).le (Q_ge _)).trans (hy i)
  obtain ⟨u,hu,su⟩ := L.bounded_log (g := frequency p) (Eventually.of_forall fun i =>
    ⟨hf i,(le_mul_of_one_le_right (zero_le_one.trans (hf i)) (hg i)).trans (ht i)⟩)
  obtain ⟨v,hv,sv⟩ := L.bounded_log (g := frequency q) (Eventually.of_forall fun i =>
    ⟨hg i,(le_mul_of_one_le_left (zero_le_one.trans (hg i)) (hf i)).trans (ht i)⟩)
  have hz := (sj.mul sm).mul (sb.mul (su.mul sv))
  rw [← add_assoc b] at hz
  exact ⟨j,m,b,u,v,hj,hm,hb',hu,hv,hz.unique ((L.size_X 1).congr
    (Eventually.of_forall he)),sj,sm,sb,su,sv⟩

theorem largest {x y : ℕ → ℝ} {u v : ℝ} (hx : L.Size x u) (hy : L.Size y v) :
    ∃ z, L.Size z (max u v) ∧ ∀ᶠ i in L.F, z i ≤ x i + y i := by
  rcases le_total u v with h|h
  · rw [max_eq_right h]
    exact ⟨y,hy,hx.pos.mono fun _ e => le_add_of_nonneg_left e.le⟩
  · rw [max_eq_left h]
    exact ⟨x,hx,hy.pos.mono fun _ e => le_add_of_nonneg_right e.le⟩

theorem lower {u v b : ℝ} (w : Word) (ε : ℝ)
    (hc : L.Size (level c) b) (hp : L.Size (frequency p) u) (hq : L.Size (frequency q) v) :
    ∃ z, L.Size z (max (b/2) (w.pair.central*(b+u+v)) + ε*(b+u+v)) ∧
      ∀ᶠ i in L.F, z i ≤ allowanceFactor w ε (c i).modl (conductor (p i) (q i)) := by
  have hs : L.Size (fun i => full (c i) (p i) (q i)) (b+u+v) := by
    rw [add_assoc]
    exact hc.mul (hp.mul hq)
  obtain ⟨z,hz,he⟩ := largest hc.sqrt (hs.rpow w.pair.central)
  exact ⟨_,hz.mul (hs.rpow ε),he.mono fun i e => mul_le_mul_of_nonneg_right e
    (Real.rpow_nonneg (zero_le_one.trans (full_ge _ _ _)) _)⟩

end TruthMines.Results.SubWeyl.Ray
