module

public import TruthMines.Results.RadoBoundedness.PadicColoring

/-!
# Equal coefficient residues at a prime power

The cuts at one third, one half and two thirds separate all sums of at most
three positive unit residues from zero. A valuation colour makes the reduction
at the minimum valuation valid modulo the full prime power.
-/

@[expose] public section

namespace TruthMines.RadoBoundedness

private def residueBand (q x : ℕ) : Fin 4 :=
  if 3*x < q then 0 else if 2*x < q then 1 else if 3*x < 2*q then 2 else 3

private lemma no_multiple_between {q n j : ℕ} (h : j*q < n) (h' : n < (j+1)*q) :
    ¬ q ∣ n := by
  rintro ⟨s, rfl⟩
  by_cases hs : s ≤ j
  · exact h.not_ge (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right q hs)
  · exact h'.not_ge (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right q (show j+1 ≤ s by omega))

private lemma band_bounds {q x : ℕ} (hq : 3 < q) (hx : x < q) (hu : q.Coprime x) :
    (0 < x ∧ 3*x < q ∧ residueBand q x = 0) ∨
    (q < 3*x ∧ 2*x < q ∧ residueBand q x = 1) ∨
    (q < 2*x ∧ 3*x < 2*q ∧ residueBand q x = 2) ∨
    (2*q < 3*x ∧ x < q ∧ residueBand q x = 3) := by
  have hnd (m : ℕ) (hm : 0 < m) (hm' : m ≤ 3) : ¬ q ∣ m*x := by
    intro h
    have hd := hu.dvd_of_dvd_mul_right h
    have := Nat.le_of_dvd hm hd
    omega
  have hn1 := hnd 1 (by decide) (by decide)
  have hn2 := hnd 2 (by decide) (by decide)
  have hn3 := hnd 3 (by decide) (by decide)
  have hx0 : 0 < x := by
    by_contra! h; have : x = 0 := by omega
    simp [this] at hn1
  have h2 : 2*x ≠ q := fun h => hn2 (h ▸ dvd_refl q)
  have h3 : 3*x ≠ q := fun h => hn3 (h ▸ dvd_refl q)
  have h32 : 3*x ≠ 2*q := fun h => hn3 (h ▸ ⟨2, Nat.mul_comm _ _⟩)
  unfold residueBand
  split <;> rename_i h
  · exact Or.inl ⟨hx0, h, rfl⟩
  split <;> rename_i h'
  · exact Or.inr (Or.inl ⟨by omega, h', rfl⟩)
  split <;> rename_i h''
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h'', rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, hx, rfl⟩))

private lemma band_sums {q x y z : ℕ} (hq : 3 < q) (hx : x < q) (hy : y < q) (hz : z < q)
    (hux : q.Coprime x) (huy : q.Coprime y) (huz : q.Coprime z)
    (hxy : residueBand q x = residueBand q y) (hyz : residueBand q y = residueBand q z) :
    (¬ q ∣ x) ∧ (¬ q ∣ x+y) ∧ (¬ q ∣ x+y+z) := by
  have one : ¬ q ∣ x := by
    intro h
    have := hux.gcd_eq_one
    rw [Nat.gcd_eq_left h] at this
    omega
  refine ⟨one, ?_⟩
  have by' := band_bounds hq hy huy
  have bz := band_bounds hq hz huz
  rw [← hxy] at by'
  rw [← hyz, ← hxy] at bz
  rcases band_bounds hq hx hux with ⟨h1,h2,hc⟩ | ⟨h1,h2,hc⟩ | ⟨h1,h2,hc⟩ | ⟨h1,h2,hc⟩ <;>
    simp [hc] at by' bz <;> obtain ⟨hy1,hy2⟩ := by' <;> obtain ⟨hz1,hz2⟩ := bz
  · exact ⟨no_multiple_between (j := 0) (by omega) (by omega),
      no_multiple_between (j := 0) (by omega) (by omega)⟩
  · exact ⟨no_multiple_between (j := 0) (by omega) (by omega),
      no_multiple_between (j := 1) (by omega) (by omega)⟩
  · exact ⟨no_multiple_between (j := 1) (by omega) (by omega),
      no_multiple_between (j := 1) (by omega) (by omega)⟩
  · exact ⟨no_multiple_between (j := 1) (by omega) (by omega),
      no_multiple_between (j := 2) (by omega) (by omega)⟩

/-- Equal unit coefficients modulo `p^k > 3` give an avoiding colouring with
four angular colours for each of the `k` valuation classes. -/
theorem avoidsThree_of_equal_unit_residues {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : 3 < p^k) {a b c : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hab : ((p^k : ℕ) : ℤ) ∣ a-b) (hac : ((p^k : ℕ) : ℤ) ∣ a-c) :
    AvoidsThree a b c (4*k) := by
  classical
  let q := p^k
  have qpos : 0 < q := by dsimp [q]; positivity
  let v (n : ℕ) := n.factorization p
  let u (n : ℕ) := n / p^v n
  let r (n : ℕ) := u n % q
  let band (n : ℕ) := residueBand q (r n)
  let col (n : ℕ) : Fin (4*k) :=
    ⟨4*(v n % k) + (band n).val, by have := Nat.mod_lt (v n) hk; have := (band n).isLt; omega⟩
  refine ⟨col, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have colours (i j : ℕ) (h : col i = col j) :
      v i % k = v j % k ∧ band i = band j := by
    have hh := congrArg Fin.val h
    change 4*(v i % k) + (band i).val = 4*(v j % k) + (band j).val at hh
    have := (band i).isLt
    have := (band j).isLt
    exact ⟨by omega, Fin.ext (by omega)⟩
  obtain ⟨vxy, bxy⟩ := colours x y hxy
  obtain ⟨vyz, byz⟩ := colours y z hyz
  let m := min (v x) (min (v y) (v z))
  have mx : m ≤ v x := by dsimp [m]; omega
  have my : m ≤ v y := by dsimp [m]; omega
  have mz : m ≤ v z := by dsimp [m]; omega
  have min_mem : m = v x ∨ m = v y ∨ m = v z := by dsimp [m]; omega
  have modmin : m % k = v x % k := by rcases min_mem with h | h | h <;> simp_all only
  let w (n : ℕ) := p^(v n-m)*u n
  have strip (n : ℕ) (hn : m ≤ v n) : p^m*w n = n := by
    dsimp [w]
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have reduced : a * w x + b * w y + c * w z = 0 := by
    have sx := congrArg (fun n : ℕ => (n : ℤ)) (strip x mx)
    have sy := congrArg (fun n : ℕ => (n : ℤ)) (strip y my)
    have sz := congrArg (fun n : ℕ => (n : ℤ)) (strip z mz)
    push_cast at sx sy sz
    rw [← sx, ← sy, ← sz] at heq
    have hprod : (p : ℤ)^m * (a * w x + b * w y + c * w z) = 0 := by
      ring_nf at heq ⊢
      exact heq
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  have ab : (a : ZMod q) = b := by
    apply sub_eq_zero.mp
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hab
  have ac : (a : ZMod q) = c := by
    apply sub_eq_zero.mp
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hac
  have au : IsUnit (a : ZMod q) := by
    apply isUnit_intCast_zmod_of_vp_zero hp
    · rintro rfl; simp at ha
    · unfold vp
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun h => ha (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have rr : (w x : ZMod q) + w y + w z = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod q) reduced
    push_cast at h
    rw [← ab, ← ac] at h
    exact au.mul_right_inj.mp (by simpa [mul_add] using h : (a : ZMod q) * (w x + w y + w z) = a * 0)
  have residue (n : ℕ) (hn : m ≤ v n) (hn' : m % k = v n % k) :
      (w n : ZMod q) = if m = v n then (r n : ℕ) else 0 := by
    split <;> rename_i h
    · simp [w, r, h]
    · have hd := (Nat.modEq_iff_dvd' hn).mp hn'
      have hk' := Nat.le_of_dvd (show 0 < v n - m by omega) hd
      have hd' : q ∣ w n := dvd_mul_of_dvd_left (pow_dvd_pow p hk') _
      simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd'
  rw [residue x mx modmin, residue y my (modmin.trans vxy),
    residue z mz ((modmin.trans vxy).trans vyz)] at rr
  have ltq (n : ℕ) : r n < q := Nat.mod_lt _ qpos
  have cop (n : ℕ) (hn : 0 < n) : q.Coprime (r n) := by
    change Nat.gcd q (u n % q) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact (Nat.coprime_ordCompl hp hn.ne').pow_left k
  have bad (i j l : ℕ) (hi : 0 < i) (hj : 0 < j) (hl : 0 < l)
      (bij : band i = band j) (bjl : band j = band l) :=
    band_sums hq (ltq i) (ltq j) (ltq l) (cop i hi) (cop j hj) (cop l hl) bij bjl
  have bx := bad x y z hx hy hz bxy byz
  have by' := bad y z x hy hz hx byz (bxy.trans byz).symm
  have bz := bad z x y hz hx hy (bxy.trans byz).symm bxy
  have divides (n : ℕ) (h : (n : ZMod q) = 0) : p^k ∣ n := (ZMod.natCast_eq_zero_iff n q).mp h
  by_cases ex : m = v x <;> by_cases ey : m = v y <;> by_cases ez : m = v z <;>
    simp (disch := assumption) only [ite_eq_left, ite_eq_right, Nat.cast_zero, zero_add, add_zero] at rr
  · exact bx.2.2 (divides _ (by push_cast; exact rr))
  · exact bx.2.1 (divides _ (by push_cast; exact rr))
  · exact bz.2.1 (divides _ (by push_cast; simpa [add_comm] using rr))
  · exact bx.1 (divides _ rr)
  · exact by'.2.1 (divides _ (by push_cast; exact rr))
  · exact by'.1 (divides _ rr)
  · exact bz.1 (divides _ rr)
  · exact min_mem.elim ex (fun h => h.elim ey ez)

/-- The common divisors of the two coefficient differences in a primitive
eight-colour obstruction can only be divisors of six. -/
theorem difference_gcd_dvd_six_of_not_avoids_eight {a b c : ℤ}
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 8) :
    Nat.gcd (a-b).natAbs (a-c).natAbs ∣ 6 := by
  let g := Nat.gcd (a-b).natAbs (a-c).natAbs
  have absDvd {n : ℕ} {z : ℤ} : n ∣ z.natAbs ↔ (n : ℤ) ∣ z :=
    Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs
  have localBound {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hk' : k ≤ 2)
      (hd : p^k ∣ g) : p^k ≤ 3 := by
    by_contra! hq
    have hab := absDvd.mp (hd.trans (Nat.gcd_dvd_left _ _))
    have hac := absDvd.mp (hd.trans (Nat.gcd_dvd_right _ _))
    have hpk : (p : ℤ) ∣ ((p^k : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p hk.ne'
    have hpa : ¬ (p : ℤ) ∣ a := by
      intro hpA
      have hpB : (p : ℤ) ∣ b := by
        convert dvd_sub hpA (hpk.trans hab) using 1; ring
      have hpC : (p : ℤ) ∣ c := by
        convert dvd_sub hpA (hpk.trans hac) using 1; ring
      exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd (absDvd.mpr hpA)
        (absDvd.mpr hpB)) (absDvd.mpr hpC))
    exact hno (avoidsThree_mono (by omega : 4*k ≤ 8)
      (avoidsThree_of_equal_unit_residues hp hk hq hpa hab hac))
  apply (Nat.dvd_iff_prime_pow_dvd_dvd 6 g).mpr
  intro p k hp hd
  rcases k with _ | k
  · simp
  have h1 := localBound hp (k := 1) (by decide) (by decide)
    ((pow_dvd_pow p (show 1 ≤ k+1 by omega)).trans hd)
  simp only [pow_one] at h1
  have h2 := hp.two_le
  rcases k with _ | k
  · have hp' : p = 2 ∨ p = 3 := by omega
    rcases hp' with rfl | rfl <;> decide
  have h2' := localBound hp (k := 2) (by decide) (by decide)
    ((pow_dvd_pow p (show 2 ≤ k+1+1 by omega)).trans hd)
  nlinarith

/-- Every primitive eleven-colour obstruction satisfies the difference gcd
condition. -/
theorem difference_gcd_dvd_six_of_not_avoids_11 {a b c : ℤ}
    (hg : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hno : ¬ AvoidsThree a b c 11) :
    Nat.gcd (a-b).natAbs (a-c).natAbs ∣ 6 :=
  difference_gcd_dvd_six_of_not_avoids_eight hg
    (fun h => hno (avoidsThree_mono (by decide : 8 ≤ 11) h))

/-- The difference gcd gives a direct bound on the original three-variable
minimum. -/
theorem minColours_le_eight_of_difference_gcd {a : Fin 3 → ℤ}
    (hg : Nat.gcd (Nat.gcd (a 0).natAbs (a 1).natAbs) (a 2).natAbs = 1)
    (hd : ¬ Nat.gcd (a 0 - a 1).natAbs (a 0 - a 2).natAbs ∣ 6) :
    minColours a ≤ 8 := by
  apply minColours_le_of_avoids
  apply avoidsColoring_of_avoidsThree
  by_contra hno
  exact hd (difference_gcd_dvd_six_of_not_avoids_eight hg hno)

/-- A primitive triple with shared primes 11, 2 and 3, and a distinct
singleton prime cube in every coefficient. The signed coefficients are all
4 modulo 13. -/
theorem avoidsThree_four_shared_prime_example :
    AvoidsThree (22*277^3) (33*227^3) (-(6*461^3)) 4 :=
  avoidsThree_of_equal_unit_residues (p := 13) (k := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end TruthMines.RadoBoundedness
