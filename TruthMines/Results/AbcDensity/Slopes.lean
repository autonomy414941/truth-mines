module

public import TruthMines.Core.NumberTheory.AbcCounting.Triples
public import TruthMines.Core.NumberTheory.AdelicPlaceCharges

/-!
# An area bound for triples with prescribed divisors

The determinant of two distinct primitive triples in a given class
is a nonzero multiple of the product of the three divisors. We retain
the dependence on the product of the two addends, even for triples
far from the diagonal.
-/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.AdelicPlaceCharges

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {m t u : RawTriple} {T X : ℝ}

def volume (m : RawTriple) := m.1 * m.2.1 * m.2.2

def divides (m t : RawTriple) := m.1 ∣ t.1 ∧ m.2.1 ∣ t.2.1 ∧ m.2.2 ∣ t.2.2

def area (t : RawTriple) : ℝ := (t.1:ℝ) * t.2.1

def slope (t : RawTriple) : ℝ := log t.1 - log t.2.1

lemma divides.gap (ht : Admissible t) (hu : Admissible u)
    (h : divides m t) (h' : divides m u) :
    volume m ∣ t.1 * u.2.1 - u.1 * t.2.1 := by
  have ha := Nat.Coprime.of_dvd h.1 h.2.1 ht.2.2.2
  have hb : t.1.Coprime t.2.2 := by
    rw [← ht.2.2.1,Nat.coprime_self_add_right]
    exact ht.2.2.2
  have hc : t.2.1.Coprime t.2.2 := by
    rw [← ht.2.2.1,Nat.coprime_add_self_right]
    exact ht.2.2.2.symm
  have hd := Nat.Coprime.mul_left (Nat.Coprime.of_dvd h.1 h.2.2 hb)
    (Nat.Coprime.of_dvd h.2.1 h.2.2 hc)
  refine hd.mul_dvd_of_dvd_of_dvd (ha.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h'.1 _))
    (Nat.dvd_sub (dvd_mul_of_dvd_right h'.2.1 _) (dvd_mul_of_dvd_right h.2.1 _))) ?_
  have h₃ := Nat.dvd_sub (dvd_mul_of_dvd_right h'.2.2 t.1) (dvd_mul_of_dvd_right h.2.2 u.1)
  rwa [← ht.2.2.1, ← hu.2.2.1,mul_add,mul_add,mul_comm u.1 t.1,Nat.add_sub_add_left] at h₃

private lemma log_gap {x y M : ℝ} (hy : 0 < y) (hy' : y ≤ T) (hm : 0 < M)
    (h : M + y ≤ x) : M/(T+M) ≤ log x - log y := by
  have hx : 0 < x := by linarith
  have ht := hy.trans_le hy'
  have hl := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at hl
  have hh : M/(T+M) + y/x ≤ 1 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h ht.le,
      mul_le_mul_of_nonneg_left hy' hm.le]
  linarith

lemma divides.separated (ht : Admissible t) (hu : Admissible u)
    (h : divides m t) (h' : divides m u) (hm : 0 < volume m)
    (hat : area t ≤ T) (hau : area u ≤ T) (hlt : u.1 * t.2.1 < t.1 * u.2.1) :
    (volume m:ℝ)/(T + volume m) ≤ slope t - slope u := by
  have ha := ht.1
  have hb := ht.2.1
  have hc := hu.1
  have hd := hu.2.1
  unfold area at hat hau
  have hT := lt_of_lt_of_le (by positivity) hat
  have hle : (u.1:ℝ)*t.2.1 ≤ T := by
    apply le_of_sq_le_sq _ hT.le
    have hh : (u.1:ℝ)*t.2.1 ≤ (t.1:ℝ)*u.2.1 := by exact_mod_cast hlt.le
    linarith only [mul_le_mul hat hau (by positivity) hT.le,
      mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (u.1:ℝ)*t.2.1)]
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (h.gap ht hu h')
  have hh : (volume m:ℝ) + (u.1:ℝ)*t.2.1 ≤ (t.1:ℝ)*u.2.1 := by
    exact_mod_cast Nat.add_le_of_le_sub hlt.le he
  refine (log_gap (by positivity) hle (by positivity) hh).trans_eq ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  unfold slope
  ring

lemma cross_inj (ht : Admissible t) (hu : Admissible u)
    (h : t.1 * u.2.1 = u.1 * t.2.1) : t = u := by
  refine frac_inj ht hu ?_
  rw [frac,frac,div_eq_div_iff (by exact_mod_cast (sum_pos ht).ne')
    (by exact_mod_cast (sum_pos hu).ne')]
  exact_mod_cast (show t.1 * u.2.2 = u.1 * t.2.2 by
    rw [← ht.2.2.1,← hu.2.2.1,mul_add,mul_add,h,mul_comm u.1 t.1])

lemma slope_range (ht : Admissible t) (hx : (t.2.2:ℝ) ≤ X) :
    slope t + log X ∈ Set.Icc 0 (2*log X) := by
  have hav := ht.1
  have hbv := ht.2.1
  have he := ht.2.2.1
  have h₁ := log_le_log (by positivity) ((Nat.cast_le.mpr (show t.1 ≤ t.2.2 by omega)).trans hx)
  have h₂ := log_le_log (by positivity) ((Nat.cast_le.mpr (show t.2.1 ≤ t.2.2 by omega)).trans hx)
  have h₃ := log_nonneg (show (1:ℝ) ≤ t.1 by exact_mod_cast hav)
  have h₄ := log_nonneg (show (1:ℝ) ≤ t.2.1 by exact_mod_cast hbv)
  unfold slope
  constructor <;> linarith

theorem area_count (s : Finset RawTriple) (hx : 1 ≤ log X)
    (ht : 0 ≤ T) (hm : 0 < volume m)
    (hs : ∀ t ∈ s, Admissible t ∧ (t.2.2:ℝ) ≤ X ∧ divides m t ∧ area t ≤ T) :
    (#s : ℝ) ≤ 5*log X * (1 + T/volume m) := by
  let r := (volume m:ℝ)/(T + volume m)
  have hr : 0 < r := by unfold r; positivity
  have hbin (t : Finset RawTriple) (hst : t ⊆ s)
      (ht' : ∀ i ∈ t, ∀ j ∈ t, |slope i + log X - (slope j + log X)| ≤ r/2) :
      #t ≤ 1 := by
    have hh (i) (hi : i ∈ t) (j) (hj : j ∈ t) : i.1 * j.2.1 ≤ j.1 * i.2.1 := by
      by_contra! h
      obtain ⟨hi₀,_,hi₁,hi₂⟩ := hs i (hst hi)
      obtain ⟨hj₀,_,hj₁,hj₂⟩ := hs j (hst hj)
      have hd : r ≤ slope i - slope j := hi₁.separated hi₀ hj₀ hj₁ hm hi₂ hj₂ h
      linarith only [hd,hr,(abs_le.mp (ht' i hi j hj)).2]
    exact card_le_one.mpr (fun i hi j hj =>
      cross_inj (hs i (hst hi)).1 (hs j (hst hj)).1 (le_antisymm (hh i hi j hj) (hh j hj i hi)))
  refine (bin_bound s (fun t => slope t + log X) (by positivity : 0 < r/2)
    (by linarith : 0 ≤ 2*log X) (fun t h => slope_range (hs t h).1 (hs t h).2.1) hbin).trans ?_
  rw [Nat.cast_one,mul_one,show 2*log X/(r/2) = 4*log X*(1+T/volume m) by
    unfold r
    field_simp
    ring]
  nlinarith only [hx,mul_nonneg (by linarith : 0 ≤ log X) (by positivity : 0 ≤ T/volume m)]

end TruthMines.Results.AbcDensity
