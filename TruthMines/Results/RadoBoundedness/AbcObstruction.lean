module

public import TruthMines.Results.RadoBoundedness.AbcDivisibility
public import TruthMines.Results.RadoBoundedness.AbcHeight

/-!
# An abc triple forced by an eleven-colour obstruction

A pair of coefficients, divided by their greatest common divisor, gives
a primitive sum whose height dominates its radical by a fixed positive power.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

open UniqueFactorizationMonoid

private def reducedSum (a b : ℤ) : ℕ := (a+b).natAbs / a.natAbs.gcd b.natAbs

private theorem gcd_dvd_sum (a b : ℤ) : a.natAbs.gcd b.natAbs ∣ (a+b).natAbs :=
  Int.natCast_dvd.mp (dvd_add (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)))

private theorem gcd_mul_reducedSum (a b : ℤ) :
    a.natAbs.gcd b.natAbs * reducedSum a b = (a+b).natAbs :=
  Nat.mul_div_cancel' (gcd_dvd_sum a b)

private def heightEstimate (a b c : ℤ) : Prop :=
  max a.natAbs (max b.natAbs c.natAbs) *
    ((a+b).natAbs * (a+c).natAbs * (b+c).natAbs)^270 * (a+b+c).natAbs^314 ≤
    2^9500 * (a.natAbs * b.natAbs * c.natAbs)^380

private theorem max_sum_bound {a b c : ℤ} (hn : NonRadoThree a b c)
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) (harch : heightEstimate a b c) :
    let H := max a.natAbs (max b.natAbs c.natAbs)
    let Z := a.natAbs * b.natAbs * c.natAbs
    let D := (a+b).natAbs * (a+c).natAbs * (b+c).natAbs
    let M := max (reducedSum a b) (max (reducedSum a c) (reducedSum b c))
    H * radical (Z*D)^72 ≤ 2^9500 * M^72 := by
  dsimp only
  let H := max a.natAbs (max b.natAbs c.natAbs)
  let Z := a.natAbs * b.natAbs * c.natAbs
  let D := (a+b).natAbs * (a+c).natAbs * (b+c).natAbs
  let U := a.natAbs.gcd b.natAbs * a.natAbs.gcd c.natAbs * b.natAbs.gcd c.natAbs
  let T := (a+b+c).natAbs
  let Q := radical (Z*D)
  let M := max (reducedSum a b) (max (reducedSum a c) (reducedSum b c))
  have ha := Int.natAbs_pos.mpr hn.h₁
  have hb := Int.natAbs_pos.mpr hn.h₂
  have hd : 0 < D := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr hn.h₁₂)
    (Int.natAbs_pos.mpr hn.h₁₃)) (Int.natAbs_pos.mpr hn.h₂₃)
  have ht : 0 < T := Int.natAbs_pos.mpr hn.h₁₂₃
  have hu : 0 < U := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha)
    (Nat.gcd_pos_of_pos_left _ ha)) (Nat.gcd_pos_of_pos_left _ hb)
  change H * D^270 * T^314 ≤ 2^9500 * Z^380 at harch
  change H * Q^72 ≤ 2^9500 * M^72
  generalize (2 : ℕ) ^ 9500 = L at harch ⊢
  have harith : U^12 * Q^36 * Z^190 ≤ D^147 * T^157 :=
    Nat.le_of_dvd (by positivity) (abc_radical_dvd_of_not_avoids_11 hn hg hno)
  have hsq := Nat.pow_le_pow_left harith 2
  have hcancel : H * (U^24 * Q^72) ≤ L * D^24 := by
    apply Nat.le_of_mul_le_mul_right (c := D^270*T^314) _ (by positivity)
    calc
      _ = (H * D^270 * T^314) * (U^24 * Q^72) := by ring
      _ ≤ (L * Z^380) * (U^24 * Q^72) := Nat.mul_le_mul_right _ harch
      _ = L * (U^12 * Q^36 * Z^190)^2 := by ring
      _ ≤ L * (D^147 * T^157)^2 := Nat.mul_le_mul_left _ hsq
      _ = _ := by ring
  have prod_le : reducedSum a b * reducedSum a c * reducedSum b c ≤ M^3 := by
    have h1 : reducedSum a b ≤ M := le_max_left _ _
    have h2 : reducedSum a c ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : reducedSum b c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    calc
      _ ≤ M*M*M := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = _ := by ring
  have hd_bound : D ≤ U * M^3 := by
    calc
      D = (a.natAbs.gcd b.natAbs * reducedSum a b) * (a.natAbs.gcd c.natAbs * reducedSum a c) *
          (b.natAbs.gcd c.natAbs * reducedSum b c) := by simp [D, gcd_mul_reducedSum]
      _ = U * (reducedSum a b * reducedSum a c * reducedSum b c) := by dsimp [U]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ prod_le
  apply Nat.le_of_mul_le_mul_right (c := U^24) _ (by positivity)
  calc
    _ = H * (U^24 * Q^72) := by ring
    _ ≤ L * D^24 := hcancel
    _ ≤ L * (U * M^3)^24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd_bound 24)
    _ = _ := by ring

/-- The magnitudes of two reduced signed coefficients and their reduced sum
give a primitive positive abc sum in some order. Its height and radical
satisfy the displayed bounds against the height of the original equation. -/
def PrimitiveAbcPair (H : ℕ) (a b : ℤ) : Prop :=
  let g := a.natAbs.gcd b.natAbs
  let x := a.natAbs / g
  let y := b.natAbs / g
  let w := (a+b).natAbs / g
  let K := max x (max y w)
  let r := radical (x*y*w)
  0 < x ∧ 0 < y ∧ 0 < w ∧ Nat.Coprime x y ∧
    (x+y=w ∨ x+w=y ∨ y+w=x) ∧ H*r^72 ≤ 2^9500*K^72 ∧ r^72 ≤ 2^9501*K^71

private theorem pair_of_bound {a b : ℤ} {H N : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0)
    (hA : a.natAbs ≤ H) (hB : b.natAbs ≤ H)
    (hN : 0 < N) (hd : a.natAbs * b.natAbs * (a+b).natAbs ∣ N)
    (hbound : H * radical N^72 ≤ 2^9500 * (reducedSum a b)^72) : PrimitiveAbcPair H a b := by
  let g := a.natAbs.gcd b.natAbs
  let x := a.natAbs/g
  let y := b.natAbs/g
  let w := reducedSum a b
  let r := radical (x*y*w)
  let K := max x (max y w)
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b.natAbs := Nat.gcd_dvd_right _ _
  have hgs : g ∣ (a+b).natAbs := gcd_dvd_sum _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
  have hx := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hga) hg
  have hy := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hgb) hg
  have hw := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hs) hgs) hg
  have hxr : g*x=a.natAbs := Nat.mul_div_cancel' hga
  have hyr : g*y=b.natAbs := Nat.mul_div_cancel' hgb
  have hwr : g*w=(a+b).natAbs := Nat.mul_div_cancel' hgs
  have hsum : x+y=w ∨ x+w=y ∨ y+w=x := by
    have hsign : a.natAbs+b.natAbs=(a+b).natAbs ∨ a.natAbs+(a+b).natAbs=b.natAbs ∨
        b.natAbs+(a+b).natAbs=a.natAbs := by omega
    rw [← hxr, ← hyr, ← hwr] at hsign
    simp only [← Nat.mul_add, mul_right_inj' hg.ne'] at hsign
    exact hsign
  have hr : r ≤ radical N := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical
    ((Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hga) (Nat.div_dvd_of_dvd hgb))
      (Nat.div_dvd_of_dvd hgs)).trans hd) hN.ne')
  have hK : w ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 < K := lt_of_lt_of_le (show 0 < w from hw) hK
  have hKH : K ≤ 2*H := by
    have hs' := Int.natAbs_add_le a b
    have hx' : x≤a.natAbs := Nat.div_le_self _ _
    have hy' : y≤b.natAbs := Nat.div_le_self _ _
    have hw' : w≤(a+b).natAbs := Nat.div_le_self _ _
    dsimp only [K]
    omega
  have h1 : H*r^72 ≤ 2^9500*K^72 :=
    (Nat.mul_le_mul_left H (Nat.pow_le_pow_left hr 72)).trans
      (hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 72)))
  refine ⟨hx,hy,hw,Nat.coprime_div_gcd_div_gcd hg,hsum,h1,?_⟩
  change r^72 ≤ 2^9501*K^71
  apply Nat.le_of_mul_le_mul_left (c := K) _ hK0
  calc
    K*r^72 ≤ (2*H)*r^72 := Nat.mul_le_mul_right _ hKH
    _ = 2*(H*r^72) := by ring
    _ ≤ 2*(2^9500*K^72) := Nat.mul_le_mul_left _ h1
    _ = _ := by
      rw [pow_succ (2 : ℕ) 9500, pow_succ K 71]
      generalize (2 : ℕ)^9500 = L
      ring

private theorem height_swap₁₂ {a b c : ℤ} (h : heightEstimate a b c) : heightEstimate b a c := by
  simpa only [heightEstimate, max_comm, max_left_comm, max_assoc, add_comm, add_left_comm,
    add_assoc, mul_comm, mul_left_comm, mul_assoc] using h

private theorem height_swap₂₃ {a b c : ℤ} (h : heightEstimate a b c) : heightEstimate a c b := by
  simpa only [heightEstimate, max_comm, max_left_comm, max_assoc, add_comm, add_left_comm,
    add_assoc, mul_comm, mul_left_comm, mul_assoc] using h

private theorem height_neg {a b c : ℤ} (h : heightEstimate (-a) (-b) (-c)) :
    heightEstimate a b c := by
  simpa only [heightEstimate, ← neg_add, Int.natAbs_neg] using h

private theorem height_all_signs {a b c : ℤ} (hn : NonRadoThree a b c)
    (hno : ¬ AvoidsThree a b c 11) : heightEstimate a b c := by
  have ordered {x y z : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hz : z < 0)
      (hN : NonRadoThree x y z) (hNo : ¬ AvoidsThree x y z 11) : heightEstimate x y z := by
    have h := abc_arch_height (c := -z) hx hxy (by omega) (by simpa using hN) (by simpa using hNo)
    simpa only [heightEstimate, Int.natAbs_neg, sub_eq_add_neg, neg_neg] using h
  have pos {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : z < 0)
      (hN : NonRadoThree x y z) (hNo : ¬ AvoidsThree x y z 11) : heightEstimate x y z := by
    rcases le_total x y with h | h
    · exact ordered hx h hz hN hNo
    · exact height_swap₁₂ (ordered hy h hz (nonRadoThree_swap₁₂ hN)
        (fun hh => hNo (avoidsThree_swap₁₂ hh)))
  have firstPos {x y z : ℤ} (hx : 0 < x) (hN : NonRadoThree x y z)
      (hNo : ¬ AvoidsThree x y z 11) : heightEstimate x y z := by
    rcases lt_or_gt_of_ne hN.h₂ with hy | hy <;> rcases lt_or_gt_of_ne hN.h₃ with hz | hz
    · apply height_neg
      apply height_swap₁₂
      apply height_swap₂₃
      exact pos (by omega) (by omega) (by omega)
        (nonRadoThree_swap₂₃ (nonRadoThree_swap₁₂ (nonRadoThree_neg hN)))
        (fun hh => hNo (avoidsThree_neg (avoidsThree_swap₁₂ (avoidsThree_swap₂₃ hh))))
    · exact height_swap₂₃ (pos hx hz hy (nonRadoThree_swap₂₃ hN)
        (fun hh => hNo (avoidsThree_swap₂₃ hh)))
    · exact pos hx hy hz hN hNo
    · exact (hNo (avoidsThree_mono (by decide : 1 ≤ 11) (avoidsThree_of_pos hx hy hz))).elim
  rcases lt_or_gt_of_ne hn.h₁ with ha | ha
  · exact height_neg (firstPos (neg_pos.mpr ha) (nonRadoThree_neg hn)
      (fun hh => hno (avoidsThree_neg hh)))
  · exact firstPos ha hn hno

/-- For a primitive signed triple requiring more than eleven colours,
one of its three coefficient pairs yields a primitive abc triple
satisfying `r ^ 72 ≤ 2 ^ 9501 * K ^ 71` for its radical `r` and height `K`. -/
theorem primitive_abc_pair_of_not_avoids_11 {a b c : ℤ}
    (hn : NonRadoThree a b c)
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) :
    let H := max a.natAbs (max b.natAbs c.natAbs)
    PrimitiveAbcPair H a b ∨ PrimitiveAbcPair H a c ∨ PrimitiveAbcPair H b c := by
  let H := max a.natAbs (max b.natAbs c.natAbs)
  let N := (a.natAbs*b.natAbs*c.natAbs) * ((a+b).natAbs*(a+c).natAbs*(b+c).natAbs)
  let M := max (reducedSum a b) (max (reducedSum a c) (reducedSum b c))
  have hM : H*radical N^72 ≤ 2^9500*M^72 :=
    max_sum_bound hn hg hno (height_all_signs hn hno)
  have hA : a.natAbs ≤ H := le_max_left _ _
  have hB : b.natAbs ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hC : c.natAbs ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hN : 0 < N := by
    have := Int.natAbs_pos.mpr hn.h₁
    have := Int.natAbs_pos.mpr hn.h₂
    have := Int.natAbs_pos.mpr hn.h₃
    have := Int.natAbs_pos.mpr hn.h₁₂
    have := Int.natAbs_pos.mpr hn.h₁₃
    have := Int.natAbs_pos.mpr hn.h₂₃
    dsimp [N]; positivity
  have hchoice : M = reducedSum a b ∨ M = reducedSum a c ∨ M = reducedSum b c := by
    dsimp [M]; omega
  rcases hchoice with h | h | h <;> rw [h] at hM
  · left
    apply pair_of_bound hn.h₁ hn.h₂ hn.h₁₂ hA hB hN _ hM
    exact ⟨c.natAbs*(a+c).natAbs*(b+c).natAbs, by dsimp [N]; ring⟩
  · right; left
    apply pair_of_bound hn.h₁ hn.h₃ hn.h₁₃ hA hC hN _ hM
    exact ⟨b.natAbs*(a+b).natAbs*(b+c).natAbs, by dsimp [N]; ring⟩
  · right; right
    apply pair_of_bound hn.h₂ hn.h₃ hn.h₂₃ hB hC hN _ hM
    exact ⟨a.natAbs*(a+b).natAbs*(a+c).natAbs, by dsimp [N]; ring⟩

/-- A primitive coefficient vector with `minColours > 11` has an explicitly
indexed pair satisfying the primitive abc bounds. -/
theorem exists_primitive_abc_pair_of_11_lt_minColours (a : Fin 3 → ℤ)
    (hn : ¬ RadoCondition a)
    (hg : Nat.gcd (Nat.gcd (a 0).natAbs (a 1).natAbs) (a 2).natAbs = 1)
    (hcol : 11 < minColours a) :
    ∃ i j : Fin 3, i < j ∧
      PrimitiveAbcPair (max (a 0).natAbs (max (a 1).natAbs (a 2).natAbs)) (a i) (a j) := by
  have h := primitive_abc_pair_of_not_avoids_11 (nonRadoThree_of_not_radoCondition hn)
    hg (fun hh => (not_lt_of_ge (minColours_le_of_avoids (avoidsColoring_of_avoidsThree hh))) hcol)
  rcases h with h | h | h
  · exact ⟨0,1,by decide,h⟩
  · exact ⟨0,2,by decide,h⟩
  · exact ⟨1,2,by decide,h⟩

private theorem height_bound_from_primitive_pair {H C : ℕ} {a b : ℤ}
    (hpair : PrimitiveAbcPair H a b)
    (habc : ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      (x+y)^100 ≤ C * radical (x*y*(x+y))^101) :
    H ≤ 2^9500 * (C^72 * (2^9501)^101)^72 := by
  let g := a.natAbs.gcd b.natAbs
  let x := a.natAbs/g
  let y := b.natAbs/g
  let w := (a+b).natAbs/g
  let K := max x (max y w)
  let r := radical (x*y*w)
  change 0 < x ∧ 0 < y ∧ 0 < w ∧ Nat.Coprime x y ∧
    (x+y=w ∨ x+w=y ∨ y+w=x) ∧ H*r^72 ≤ 2^9500*K^72 ∧ r^72 ≤ 2^9501*K^71 at hpair
  rcases hpair with ⟨hx,hy,hw,hcop,hadd,hH,hr⟩
  have hK : K^100 ≤ C*r^101 := by
    rcases hadd with h | h | h
    · have hmax : K = x+y := by dsimp [K]; omega
      simpa only [hmax, r, ← h] using habc x y hx hy hcop
    · have hxw : Nat.Coprime x w := (Nat.coprime_add_iff_right (dvd_refl x)).mp (h ▸ hcop)
      have hmax : K = x+w := by dsimp [K]; omega
      simpa only [hmax, r, ← h, mul_comm, mul_left_comm, mul_assoc] using habc x w hx hw hxw
    · have hyw : Nat.Coprime y w := (Nat.coprime_add_iff_right (dvd_refl y)).mp (h ▸ hcop.symm)
      have hmax : K = y+w := by dsimp [K]; omega
      simpa only [hmax, r, ← h, mul_comm, mul_left_comm, mul_assoc] using habc y w hy hw hyw
  have hKpos : 0 < K := hx.trans_le (le_max_left _ _)
  have h29 : K^29 ≤ C^72 * (2^9501)^101 := by
    apply Nat.le_of_mul_le_mul_right (c := K^7171) _ (pow_pos hKpos _)
    calc
      K^29 * K^7171 = (K^100)^72 := by rw [← pow_add, ← pow_mul]
      _ ≤ (C*r^101)^72 := Nat.pow_le_pow_left hK 72
      _ = C^72 * (r^72)^101 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ C^72 * (2^9501*K^71)^101 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 101)
      _ = _ := by rw [mul_pow, ← pow_mul K, Nat.mul_assoc]
  have hr0 : 1 ≤ r^72 := Nat.one_le_pow _ _ (Nat.radical_pos _)
  calc
    H = H*1 := (Nat.mul_one _).symm
    _ ≤ H*r^72 := Nat.mul_le_mul_left _ hr0
    _ ≤ 2^9500*K^72 := hH
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((Nat.le_self_pow (by decide : (29:ℕ) ≠ 0) K).trans h29) 72)

/-- The positive-integer abc estimate at exponent `1 + 1/100` implies
a uniform coefficient-height bound for all primitive equations requiring
more than eleven colours. The abc estimate is an explicit hypothesis. -/
theorem bounded_obstruction_height_of_abc_estimate
    (habc : ∃ C : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      (x+y)^100 ≤ C * radical (x*y*(x+y))^101) :
    ∃ B : ℕ, ∀ a : Fin 3 → ℤ, ¬ RadoCondition a →
      Nat.gcd (Nat.gcd (a 0).natAbs (a 1).natAbs) (a 2).natAbs = 1 →
      11 < minColours a → ∀ i, (a i).natAbs ≤ B := by
  obtain ⟨C,hC⟩ := habc
  refine ⟨2^9500 * (C^72 * (2^9501)^101)^72, ?_⟩
  intro a hn hg hcol i
  obtain ⟨j,k,_,hp⟩ := exists_primitive_abc_pair_of_11_lt_minColours a hn hg hcol
  have hH := height_bound_from_primitive_pair hp hC
  apply le_trans _ hH
  fin_cases i <;> simp

end TruthMines.RadoBoundedness
