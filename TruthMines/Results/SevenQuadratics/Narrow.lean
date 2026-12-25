module

public import TruthMines.Results.SevenQuadratics.Polynomial
public import TruthMines.Results.SevenQuadratics.RationalBounds

/-! Estimates in one interval of offsets by comparison with the rational point. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X M q J : ℕ} [NeZero M] [NeZero X] [NeZero q]
  {S : Finset (Sample M X)} {r : Sample M X → ℕ}
  {f : I → ℤ → ℂ} {g h : ℤ → ℂ}

lemma Arc.slow {k : Sample M X} {n : ℕ} (ha : Arc k q J n) :
    Slow (wave (offset k q n : ZMod (q * Period M X))) X J := by
  refine ⟨wave_norm _, fun t ↦ (wave_change _ _).trans ?_⟩
  have hc : |(offset k q n:ℝ)| ≤ (M:ℝ)*q*(J+1) := by exact_mod_cast ha.hi.le
  have hm := qpos M
  have hq := qpos q
  have hx := qpos X
  calc
    _ ≤ 16 * ((M:ℝ)*q*(J+1)) * |(t:ℝ)| / (q * (M * X * X) : ℕ) := by
      unfold Period
      gcongr
    _ = _ := by push_cast; field_simp

def sampleMass (Q : Form) (X : ℕ) {M : ℕ} [NeZero M] [NeZero X]
    (f : I → ℤ → ℂ) (g h : ℤ → ℂ) (S : Finset (Sample M X)) :=
  ∑ k ∈ S, ‖expBox Q (wave k) (interval X) f g h‖

lemma sample_transfer {Q : Form} {C : ℝ} {d : ℕ}
    (ht : Transfer (fun p : Pts ℤ ↦ Q.eval p) C d) (ha : ∀ k ∈ S, Arc k q J (r k))
    {B : ℝ} (hb : ∀ t, rationalMass Q X f g h q t ≤ B) :
    sampleMass Q X f g h S ≤ C * ((J:ℝ)+1)^d * (multiplicity M * B) := by
  let W := fun (k : Sample M X) (p : Pts ℤ) ↦ wave (r k : ZMod q) (Q.eval p) * weight f g h p
  let χ := fun k ↦ wave (offset k q (r k) : ZMod (q * Period M X))
  have hr : RectBound S X W (multiplicity M * B) := by
    intro t
    let A := fun v : ZMod q ↦ ‖rect X t (fun p ↦ wave v (Q.eval p) * weight f g h p)‖
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb t) (Nat.cast_nonneg _))
    rw [rationalMass,mul_sum]
    apply sum_count (fun k ↦ (r k : ZMod q)) (g := fun v ↦ (multiplicity M:ℝ) * A v)
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,(ZMod.isUnit_iff_coprime _ _).mpr (ha k hk).cop⟩
    intro v _ U hU he
    calc
      _ = ∑ _k ∈ U, A v := sum_congr rfl fun k hk ↦ by rw [← he k hk]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast arc_fiber (fun k hk ↦ ha k (hU hk)) v he) (norm_nonneg _)
  have hc : ∀ k ∈ S, Slow (χ k) X J := fun k hk ↦ (ha k hk).slow
  refine le_trans ?_ (ht (NeZero.pos X) hc hr 0)
  apply sum_le_sum
  intro k _
  have he : (q:ℤ)*k.val = r k * (Period M X : ℤ) + offset k q (r k) := by
    unfold offset; ring
  have hs : (box (interval X)).filter (fun p ↦ (0:Pts ℤ) ≤ p) = box (interval X) :=
    filter_true_of_mem fun _ hp ↦ box_pos hp
  rw [rect,hs,expBox]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [wave_split k (r k) (offset k q (r k)) he]
  unfold W χ weight
  ring

def Narrow (Q : Form) (M : ℕ) [NeZero M] (η C : ℝ) (d : ℕ) : Prop :=
  ∀ {X q J : ℕ} [NeZero X] [NeZero q] {S : Finset (Sample M X)}
    {r : Sample M X → ℕ} {f : I → ℤ → ℂ} {g h : ℤ → ℂ},
    q ≤ X → (∀ k ∈ S, Arc k q J (r k)) → BoxInputs X f g h →
    sampleMass Q X f g h S ≤ C * ((J:ℝ)+1)^d / (q:ℝ)^(1+η) * (X:ℝ)^7 ∧
    ∀ δ : ℝ, 0 ≤ δ → Cancels X f g h δ →
      sampleMass Q X f g h S ≤ C * ((J:ℝ)+1)^d * (q:ℝ)^8 * δ * (X:ℝ)^7

omit [NeZero q] [NeZero X] in
lemma narrow (Q : Form) (hQ : Q.Generic) (M : ℕ) [NeZero M] :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, Narrow Q M η C d := by
  obtain ⟨η,hη,A,hA,hp⟩ := rational_saving Q hQ
  obtain ⟨D,hD,d,ht⟩ := (degree_eval Q).transfer
  have hm : 0 < (multiplicity M:ℝ) := by unfold multiplicity; positivity
  refine ⟨η,hη,D*multiplicity M*(A+1),by positivity,d,?_⟩
  intro X q J hX hq S r f g k hqx ha hf
  constructor
  · refine (sample_transfer ht ha (hp hqx hf)).trans ?_
    calc
      _ = D*multiplicity M*A * ((J:ℝ)+1)^d / (q:ℝ)^(1+η) * (X:ℝ)^7 := by ring
      _ ≤ _ := by gcongr; linarith
  · intro δ hd hk
    refine (sample_transfer ht ha (rational_cancel Q hd hk)).trans ?_
    calc
      _ = D*multiplicity M*1 * ((J:ℝ)+1)^d * (q:ℝ)^8 * δ * (X:ℝ)^7 := by ring
      _ ≤ _ := by gcongr; linarith

end TruthMines.Results.SevenQuadratics
