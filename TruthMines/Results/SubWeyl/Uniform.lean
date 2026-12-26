module

public import TruthMines.Results.SubWeyl.Power

/-!
# Uniform logarithmic twists on the real quadratic lattice

The same estimate, with any fixed positive loss ε, also gains a
factor M^(-ε/2) after normalization by the square root of the volume.
This summable version avoids any sharp truncation of the norm shells.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped ContDiff

def Pair.central (w : Pair) := (w.k+w.l)/2 - 1/4

theorem Word.adapt (w : Word) (m t : ℝ) :
    ∃ v : Word, v.pair.cost m t ≤ m/2+w.pair.central*t := by
  by_cases h : (w.pair.l-w.pair.k-1/2)*(m-t/2) ≤ 0
  · exact ⟨w,by unfold Pair.cost Pair.central; linarith⟩
  · refine ⟨.B w,?_⟩
    simp only [Word.pair,Pair.B,Pair.cost,Pair.central]
    linarith

def character (f : ℝ → ℂ) (p x : ℝ) := f x * wave (p*log x)

def conductor (p q : ℝ) := (2+|p|)*(2+|q|)

theorem conductor_ge (p q : ℝ) : 1 ≤ conductor p q :=
  one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg p]) (by linarith [abs_nonneg q])

theorem conductor_pos (p q : ℝ) : 0 < conductor p q := zero_lt_one.trans_le (conductor_ge p q)

variable {L : Scale} {K : Set ℝ} {p q : ℕ → ℝ} {B : ℕ → Frame} {m u v : ℝ}
  {f g : Window}

theorem window_estimate (A : Angle) (w : Word) (hc : IsCompact K) (h0 : (0:ℝ) ∉ K)
    (hf : Light L f) (hi : Inside L f K) (hg : Light L g) (hj : Inside L g K)
    (hb : L.Size (volume B) m) (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : L.Size (frequency p) u) (hq : L.Size (frequency q) v) (a : ℝ)
    (ha : m ≤ u+v → m/2 + w.pair.central*(u+v) ≤ a) :
    L.Upper (fun n => ‖centered A (B n) (character (f n) (p n)) (character (g n) (q n))‖) a := by
  obtain ⟨W,hW⟩ := w.adapt m (u+v)
  exact mix_estimate A hb hm hu hv (fun e => hW.trans (ha e))
    (log_mix W hu hp hf hc h0 hi) (log_mix W hv hq hg hc h0 hj)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem compact_light {F : E → ℝ → ℂ} (hc : IsCompact K) (hu : IsCompact U)
    (hF : Joint F) (hs : ∀ a ∈ U, tsupport (F a) ⊆ K) {θ : ℕ → E}
    (hθ : ∀ i, θ i ∈ U) : Light L (fun i => F (θ i)) := by
  refine SymbolOn.light ?_ (Eventually.of_forall fun i => hs _ (hθ i)) hc
  refine ⟨Eventually.of_forall fun _ => hF.slice _,?_⟩
  intro k
  obtain ⟨C,h⟩ := (hu.prod hc).exists_bound_of_continuousOn
    (hF.jet k).continuous.continuousOn
  exact SoftOn.of_const (C := C) (Eventually.of_forall fun i x hx =>
    h (θ i,x) ⟨hθ i,hx⟩)

private theorem joint_limits (hp : ∀ i, 1 ≤ (B i).vol)
    (he : ∀ i, L.X 1 i = (i+1:ℝ)*(B i).vol*conductor (p i) (q i)) :
    ∃ j m u v, 0 ≤ j ∧ 0 ≤ m ∧ 0 ≤ u ∧ 0 ≤ v ∧ j+m+(u+v) = 1 ∧
      L.Size (fun i => (i+1:ℝ)) j ∧ L.Size (volume B) m ∧
      L.Size (frequency p) u ∧ L.Size (frequency q) v := by
  have hf : ∀ i, 1 ≤ frequency p i :=
    fun i => by unfold frequency; linarith [abs_nonneg (p i)]
  have hg : ∀ i, 1 ≤ frequency q i :=
    fun i => by unfold frequency; linarith [abs_nonneg (q i)]
  have hd : ∀ i : ℕ, 1 ≤ (i+1 : ℝ) := fun i => by simp
  have hb : ∀ i : ℕ, 1 ≤ (i+1:ℝ)*(B i).vol := fun i =>
    one_le_mul_of_one_le_of_one_le (hd i) (hp i)
  obtain ⟨j,hj,sj⟩ := L.bounded_log (g := fun i => (i+1:ℝ)) (Eventually.of_forall fun i =>
    ⟨hd i,by rw [he]; exact (le_mul_of_one_le_right (by positivity) (hp i)).trans (le_mul_of_one_le_right (zero_le_one.trans (hb i)) (conductor_ge _ _))⟩)
  obtain ⟨m,hm,sm⟩ := L.bounded_log (g := volume B) (Eventually.of_forall fun i =>
    ⟨hp i,by rw [he]; exact (le_mul_of_one_le_left (B i).nonneg (hd i)).trans (le_mul_of_one_le_right (zero_le_one.trans (hb i)) (conductor_ge _ _))⟩)
  have ht : ∀ i, frequency p i * frequency q i ≤ L.X 1 i := fun i => by
    rw [he]
    exact le_mul_of_one_le_left (conductor_pos _ _).le (hb i)
  obtain ⟨u,hu,su⟩ := L.bounded_log (g := frequency p) (Eventually.of_forall fun i =>
    ⟨hf i,(le_mul_of_one_le_right (zero_le_one.trans (hf i)) (hg i)).trans (ht i)⟩)
  obtain ⟨v,hv,sv⟩ := L.bounded_log (g := frequency q) (Eventually.of_forall fun i =>
    ⟨hg i,(le_mul_of_one_le_left (zero_le_one.trans (hg i)) (hf i)).trans (ht i)⟩)
  have hz := (sj.mul sm).mul (su.mul sv)
  exact ⟨j,m,u,v,hj,hm,hu,hv,hz.unique ((L.size_X 1).congr (Eventually.of_forall he)),sj,sm,su,sv⟩

theorem uniform_shell (A : Angle) (w : Word) {F G : E → ℝ → ℂ}
    (hc : IsCompact K) (h0 : (0:ℝ) ∉ K) (hu : IsCompact U)
    (hF : Joint F) (hs : ∀ a ∈ U, tsupport (F a) ⊆ K)
    (hG : Joint G) (ht : ∀ a ∈ U, tsupport (G a) ⊆ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ U, ∀ (B : Frame) (p q : ℝ), 1 ≤ B.vol →
      ‖centered A B (character (F a) p) (character (G a) q)‖ ≤
        C * B.vol ^ ((1:ℝ)/2-ε/2) * (conductor p q)^(w.pair.central+ε) := by
  by_contra! h
  choose θ hθ B p q hb hbad using fun n : ℕ => h (n+1) (by positivity)
  let H := fun i : ℕ => (i+1:ℝ)*(B i).vol*conductor (p i) (q i)
  have hh : ∀ i : ℕ, (i+1:ℝ) ≤ H i := fun i =>
    (le_mul_of_one_le_right (by positivity) (hb i)).trans
      (le_mul_of_one_le_right (mul_nonneg (by positivity) (B i).nonneg) (conductor_ge _ _))
  have hd : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun i => le_trans (le_add_of_nonneg_right zero_le_one) (hh i))
      tendsto_natCast_atTop_atTop
  obtain ⟨L,_,hL⟩ := Scale.realize hd fun i => lt_of_lt_of_le (by positivity) (hh i)
  obtain ⟨j,m,u,v,hj,hm,h₁,h₂,he,sj,sm,su,sv⟩ := joint_limits (L := L) hb
    (p := p) (q := q) (congrFun hL)
  let d := j+((1:ℝ)/2-ε/2)*m+(w.pair.central+ε)*(u+v)
  have hx : ∃ b, b < d ∧ (m ≤ u+v → m/2+w.pair.central*(u+v) ≤ b) := by
    by_cases h : m ≤ u+v
    · refine ⟨_,?_,fun _ => le_rfl⟩
      unfold d
      rcases eq_or_lt_of_le (add_nonneg h₁ h₂) with ht'|ht'
      · nlinarith
      · nlinarith [mul_pos hε ht',mul_nonneg hε.le (sub_nonneg.mpr h)]
    · exact ⟨d-1,by linarith, fun e => (h e).elim⟩
  obtain ⟨b,hb',hgood⟩ := hx
  have he' := window_estimate A w hc h0 (compact_light hc hu hF hs hθ)
    (Eventually.of_forall fun i => hs _ (hθ i)) (compact_light hc hu hG ht hθ)
    (Eventually.of_forall fun i => ht _ (hθ i)) sm hm h₁ h₂ su sv b hgood
  have hsize := (sj.mul (sm.rpow ((1:ℝ)/2-ε/2))).mul ((su.mul sv).rpow (w.pair.central+ε))
  exact hb'.not_ge (hsize.le (he'.mono (Eventually.of_forall fun i => (hbad i).le)))

end TruthMines.Results.SubWeyl
