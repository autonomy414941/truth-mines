module

public import TruthMines.Results.SevenQuadratics.Fejer
public import TruthMines.Results.SevenQuadratics.ArcCount

/-!
Lift a bin condition to the integers. The new integer is confined to
a bounded interval depending on the bin and is congruent to r times the
linear form modulo q. Fixing it also gives spacing at scale X / J.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

def band (L q : ℕ) (c : ℤ) (N : ℕ) :=
  Icc ((q:ℤ)*c/L - N) ((q:ℤ)*c/L + N)

lemma card_band (L q : ℕ) (c : ℤ) (N : ℕ) : #(band L q c N) = 2*N+1 := by
  rw [band,Int.card_Icc]
  omega

lemma band_mem {L q N : ℕ} (hL : 0 < L) {c t : ℤ}
    (ht : |(L:ℤ)*t - q*c| ≤ N*(L:ℤ)) : t ∈ band L q c N := by
  have hl : (0:ℤ) < L := by omega
  have h1 : t-N ≤ (q:ℤ)*c/L := Int.le_ediv_of_mul_le hl (by linarith [(abs_le.mp ht).2])
  have h2 : (q:ℤ)*c/L ≤ t+N := Int.ediv_le_of_le_mul hl (by linarith [(abs_le.mp ht).1])
  rw [band,mem_Icc]
  omega

variable {M X q J n C D : ℕ} {v c : ℤ} {k : Sample M X} [NeZero M] [NeZero X]

lemma near_lift (ha : Arc k q J n) (hv : |v| ≤ C*(X:ℤ)) (hn : Near k v c D) :
    ∃ t ∈ band (Period M X) q c (C+D), (t : ZMod q) = n * (v : ZMod q) ∧
      |(Period M X:ℤ)*t - q*c + offset k q n * v| ≤ (q:ℤ)*(D*M*X : ℤ) := by
  obtain ⟨e,he,hk⟩ := hn
  have hz : ((k.val * v : ℤ) : Sample M X) = ((c+e : ℤ) : Sample M X) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,hk]
  obtain ⟨m,hm⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp hz).dvd
  let t := (n:ℤ)*v + q*m
  have ht : (Period M X:ℤ)*t - q*c + offset k q n * v = q*e := by
    unfold offset t
    linear_combination -(q:ℤ) * hm
  have hq : (q:ℤ) ≤ X := by exact_mod_cast ha.den
  refine ⟨t,band_mem (NeZero.pos _) ?_,?_,?_⟩
  · rw [show (Period M X:ℤ)*t - q*c = q*e - offset k q n * v by linarith]
    calc
      _ ≤ |(q:ℤ)*e| + |offset k q n * v| := abs_sub _ _
      _ ≤ (X:ℤ)*(D*M*X:ℤ) + (M:ℤ)*X*(C*X:ℤ) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg q)]
        exact add_le_add (mul_le_mul hq he (abs_nonneg _) (by positivity))
          (mul_le_mul ha.close hv (abs_nonneg _) (by positivity))
      _ = _ := by unfold Period; push_cast; ring
  · simp [t]
  · rw [ht,abs_mul,abs_of_nonneg (Int.natCast_nonneg q)]
    exact mul_le_mul_of_nonneg_left he (Int.natCast_nonneg _)

omit [NeZero X] in
lemma lift_spacing (ha : Arc k q J n) {t v w : ℤ}
    (hv : |(Period M X:ℤ)*t - q*c + offset k q n * v| ≤ (q:ℤ)*(M*X:ℤ))
    (hw : |(Period M X:ℤ)*t - q*c + offset k q n * w| ≤ (q:ℤ)*(M*X:ℤ)) :
    (J:ℤ) * (v-w) ≤ (↑(2*X:ℕ):ℤ) := by
  have he : |offset k q n| * |v-w| ≤ 2*((q:ℤ)*(M*X:ℤ)) := by
    rw [← abs_mul,mul_sub,abs_le]
    constructor <;> linarith [abs_le.mp hv,abs_le.mp hw]
  have hq : (0:ℤ) < q := by exact_mod_cast ha.pos
  have hm : (0:ℤ) < M := by exact_mod_cast NeZero.pos M
  apply le_of_mul_le_mul_left _ (mul_pos hm hq)
  rw [← mul_assoc, Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (le_abs_self (v-w)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right ha.lo (abs_nonneg _)).trans ?_
  linarith

lemma count_cover {α β : Type} [Nonempty β] {s : Finset α} {T : Finset β} {A B : ℕ}
    (P : α → β → Prop) (h : ∀ a ∈ s, ∃ b ∈ T, P a b)
    (ht : ∀ b ∈ T, ∀ U ⊆ s, (∀ a ∈ U, P a b) → A * #U ≤ B) :
    A * #s ≤ B * #T := by
  choose! f hf hp using h
  have he := sum_count f hf (fun _ ↦ A) (fun _ ↦ B) (by
    intro b hb U hU hU'
    rw [sum_const,smul_eq_mul,mul_comm]
    exact ht b hb U hU fun a ha ↦ by rw [← hU' a ha]; exact hp a (hU ha))
  simpa only [sum_const,smul_eq_mul,mul_comm] using he

def rowCost (C : ℕ) := 3 * (2*(C+1)+1)

lemma near_rows (ha : Arc k q J n) {s : Finset ℤ}
    (hv : ∀ v ∈ s, |v| ≤ C*(X:ℤ)) (hn : ∀ v ∈ s, Near k v c 1) :
    q*J*#s ≤ rowCost C * X := by
  let P := fun (v t : ℤ) ↦ (t : ZMod q) = n * (v : ZMod q) ∧
    |(Period M X:ℤ)*t - q*c + offset k q n * v| ≤ (q:ℤ)*(M*X:ℤ)
  have he : ∀ v ∈ s, ∃ t ∈ band (Period M X) q c (C+1), P v t := by
    intro v h
    simpa only [P,Nat.cast_one,one_mul] using near_lift ha (hv _ h) (hn _ h)
  calc
    _ ≤ 3*X * #(band (Period M X) q c (C+1)) := by
      apply count_cover P he
      intro t _ U _ hU
      have hu := (ZMod.isUnit_iff_coprime _ _).mpr ha.cop
      have h := residue_count (s := U) (q := q) (j := J) (D := 2*X)
        (fun _ hx _ hy ↦ hu.mul_right_inj.mp ((hU _ hx).1.symm.trans (hU _ hy).1))
        (fun _ hx _ hy ↦ lift_spacing ha (c := c) (hU _ hx).2 (hU _ hy).2)
      have := ha.size
      omega
    _ = _ := by rw [card_band,rowCost]; ring

def sampleCost (M C D : ℕ) := multiplicity M * (2*(C+D)+1)

lemma near_samples [NeZero q] {S : Finset (Sample M X)} {r : Sample M X → ℕ}
    (ha : ∀ k ∈ S, Arc k q J (r k)) (hv : |v| ≤ C*(X:ℤ))
    (hn : ∀ k ∈ S, Near k v c D) :
    #S ≤ sampleCost M C D * cost (v:ZMod q) := by
  let P := fun (k : Sample M X) (t : ℤ) ↦ (t : ZMod q) = r k * (v:ZMod q)
  have he : ∀ k ∈ S, ∃ t ∈ band (Period M X) q c (C+D), P k t := by
    intro k hk
    obtain ⟨t,ht,ht',_⟩ := near_lift (ha k hk) hv (hn k hk)
    exact ⟨t,ht,ht'⟩
  calc
    _ = 1 * #S := by rw [one_mul]
    _ ≤ multiplicity M * cost (v:ZMod q) * #(band (Period M X) q c (C+D)) := by
      apply count_cover P he
      intro t _ U hU hU'
      rw [one_mul]
      let T := univ.filter (fun z : ZMod q ↦ (t:ZMod q) = z * v)
      have hT : #T ≤ cost (v:ZMod q) := by
        apply count_mul
        intro z hz z' hz'
        rw [mul_comm,mul_comm _ z']
        exact (mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2
      refine le_trans ?_ (Nat.mul_le_mul_left _ hT)
      apply count (fun k ↦ (r k:ZMod q))
      · exact fun k hk ↦ mem_filter.mpr ⟨mem_univ _,hU' k hk⟩
      exact fun z _ _ hV he ↦ arc_fiber (fun k hk ↦ ha k (hU (hV hk))) z he
    _ = _ := by rw [card_band,sampleCost]; ring

end TruthMines.Results.SevenQuadratics
