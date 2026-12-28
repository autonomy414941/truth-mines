module

public import TruthMines.Results.MetricVoting.ThreeTypes.Small
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compressing and expanding the electorate -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
  {P : V → C → ℕ} {Q : I → C → ℕ} {a : Vec} {L : ℝ} {g : V → I}

theorem types (hP : Valid P) (hc : (univ.image P).card ≤ 3) :
    ∃ (Q : I → C → ℕ) (g : V → I), (∀ v, P v = Q (g v)) ∧
      (∀ i, Function.Injective (Q i)) ∧ univ.image Q ⊆ univ.image P := by
  let S := univ.image P
  let j (v : V) : ↥S := ⟨P v,mem_image_of_mem P (mem_univ v)⟩
  have : Nonempty ↥S := ⟨j (Classical.arbitrary V)⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card I by simpa [S,I] using hc)
  let Q (i : I) := (Function.invFun e i).val
  refine ⟨Q,fun v => e (j v),fun v => ?_,?_,?_⟩
  · have eq := Function.leftInverse_invFun e.injective (j v)
    exact (congrArg Subtype.val eq).symm
  · intro i
    obtain ⟨v,_,hv⟩ := mem_image.mp (Function.invFun e i).property
    change P v = Q i at hv
    rw [← hv]
    exact (hP v).1
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact (Function.invFun e i).property

theorem frequencies (g : V → I) :
    ∃ a : Vec, (∀ i, 0 ≤ a i) ∧ (∑ i, a i = 1) ∧ ∀ f : Vec,
      ∑ v, f (g v) = (Fintype.card V : ℝ) * ∑ i, a i * f i := by
  let w (i : I) := ∑ v, mark (g v = i)
  let n : ℝ := Fintype.card V
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have eq (f : Vec) : ∑ i, w i * f i = ∑ v, f (g v) := by
    unfold w
    simp only [sum_mul]
    rw [sum_comm]
    simp [mark,ite_mul]
  have tot : ∑ i, w i = n := by simpa [n] using eq (fun _ => 1)
  refine ⟨fun i => w i/n,fun i => div_nonneg
    (sum_nonneg fun _ _ => mark_nonneg _) pos.le,?_,fun f => ?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,tot,mul_inv_cancel₀ pos.ne']
  change _ = n * _
  rw [← eq,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← mul_assoc,mul_div_cancel₀ _ pos.ne']

omit [Nonempty V] in
theorem expand {p : Lottery C} (hp : Good Q a L p)
    (freq : ∀ F : Vec, ∑ v, F (g v) = (Fintype.card V : ℝ) * ∑ i, a i * F i)
    {x : C → ℝ} {D : Vec} {f : I → C → ℝ} (bias : Bias Q x D f) :
    (∑ j, p.prob j * (∑ v, (f (g v) j - L * D (g v)))) ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left (hp x D f bias) (Nat.cast_nonneg (Fintype.card V) (α:=ℝ))
  have eq (j : C) :
      ∑ v, (f (g v) j - L * D (g v)) =
      (Fintype.card V : ℝ) * (∑ i, a i * f i j) -
        (Fintype.card V : ℝ) * (L * ∑ i, a i * D i) := by
    rw [sum_sub_distrib,← mul_sum,freq (fun i => f i j),freq D]
    ring
  simp only [eq,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,sub_nonpos]
  unfold expect at h
  rw [mul_sum] at h
  simpa only [mul_left_comm (Fintype.card V : ℝ) (p.prob _)] using h

variable [Nonempty C] {D : ℝ}

omit [Nonempty V] in
theorem metric_lift {p : Lottery C} (hn : 0 ≤ L) (le : 1+2*L ≤ D)
    (hP : Valid P) (he : ∀ v, P v = Q (g v))
    (freq : ∀ F : Vec, ∑ v, F (g v) = (Fintype.card V : ℝ) * ∑ i, a i * F i)
    (hp : Good Q a L p) :
    ∀ d : PseudoMetricSpace (V ⊕ C),
      (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
      ∀ a : C, ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
        D * ∑ v, d.dist (.inl v) (.inr a) := by
  intro m hm b
  let : PseudoMetricSpace (V ⊕ C) := m
  let c (i : C) : V ⊕ C := .inr i
  let u (v : V) : V ⊕ C := .inl v
  let x (i : C) := dist (c b) (c i)
  let y (v : V) (i : C) := dist (u v) (c i)
  change ∑ j, p.prob j * (∑ v, y v j) ≤ D * ∑ v, y v b
  change ∀ v i j, P v i < P v j → y v i ≤ y v j at hm
  let f (t : I) (i : C) := (univ.filter fun k => Q t i ≤ Q t k).inf'
    ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩ x
  let δ (t : I) := univ.sup' univ_nonempty (fun i => x i - f t i)
  have suff (t : I) (i j : C) (h : Q t i ≤ Q t j) : f t i ≤ x j :=
    inf'_le x (mem_filter.mpr ⟨mem_univ _,h⟩)
  have drop (t : I) (i j : C) (h : Q t i ≤ Q t j) : x i - x j ≤ δ t :=
    le_trans (sub_le_sub_left (suff _ _ _ h) _)
      (le_sup' (fun k => x k - f t k) (mem_univ i))
  have bias : Bias Q x δ f := ⟨fun _ => dist_nonneg,⟨b,dist_self _⟩,
    fun t => by simpa using drop t b b le_rfl,drop,suff⟩
  have mono (v : V) (i j : C) (h : Q (g v) i ≤ Q (g v) j) : y v i ≤ y v j := by
    rw [← he] at h
    rcases h.eq_or_lt with h|h
    · rw [(hP v).1 h]
    exact hm v i j h
  have tri (v : V) (j : C) : y v j ≤ y v b + x j := dist_triangle _ _ _
  have bound (v : V) (j : C) :
      y v j - D*y v b ≤ f (g v) j - L*δ (g v) := by
    have low : y v j - y v b ≤ f (g v) j := by
      refine le_inf' _ _ fun k hk => ?_
      linarith only [mono v j k (mem_filter.mp hk).2,tri v k]
    have high : δ (g v) ≤ 2*y v b := by
      refine sup'_le _ _ fun i _ => sub_le_comm.mp (le_inf' _ _ fun k hk => ?_)
      have h : x i ≤ y v b + y v i := by
        simpa only [x,y,dist_comm (c b) (u v)] using dist_triangle (c b) (u v) (c i)
      linarith only [h,mono v i k (mem_filter.mp hk).2,tri v k]
    linarith only [low,mul_le_mul_of_nonneg_left high hn,
      mul_le_mul_of_nonneg_right le (show 0 ≤ y v b from dist_nonneg)]
  have out := (sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun v _ => bound v j) (p.nonneg j))).trans (expand hp freq bias)
  simpa only [sum_sub_distrib,mul_sub,← mul_sum,← sum_mul,p.total,one_mul,sub_nonpos] using out

/-- The factor 2 always suffices for at most two rankings, even with
arbitrary numbers of candidates and weakly consistent pseudometrics. -/
theorem two_rankings (hP : Valid P) (small : (univ.image P).card ≤ 2) :
    ∃ p : Lottery C, ∀ d : PseudoMetricSpace (V ⊕ C),
      (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
      ∀ a : C, ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
        2 * ∑ v, d.dist (.inl v) (.inr a) := by
  obtain ⟨Q,g,he,inj,sub⟩ := types hP (small.trans (by decide))
  obtain ⟨a,ha,hs,freq⟩ := frequencies g
  have dup : ¬ Function.Injective Q := by
    intro hi
    have hc := (card_le_card sub).trans small
    rw [card_image_of_injective _ hi] at hc
    simp [I] at hc
  unfold Function.Injective at dup
  push Not at dup
  obtain ⟨i,j,e,ne⟩ := dup
  obtain ⟨k,tr⟩ := Three.third ne
  obtain ⟨X,top⟩ := minima Q
  have eq : X i = X j := inj i (le_antisymm (top i _) (by rw [e]; exact top j _))
  obtain ⟨p,hp⟩ := two top ha hs (L:=1/2) le_rfl tr (.inl eq)
  exact ⟨p,metric_lift (by norm_num) (by norm_num) hP he freq hp⟩

end TruthMines.MetricVoting.ThreeTypes
