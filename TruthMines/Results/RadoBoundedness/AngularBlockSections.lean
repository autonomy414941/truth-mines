module

public import TruthMines.Results.RadoBoundedness.PrimePowerSections

/-!
# Angular lifts give sections of valuation blocks

Each representative modulo the smaller coefficient power is extended by its
angular digit. The first hitting time of the resulting set then supplies the
two ordinary tags of a valuation block.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

lemma split_multiple {m q l h : ℤ} (H : m*q ∣ l+m*h) :
    ∃ δ : ℤ, l=m*δ ∧ q ∣ h+δ := by
  obtain ⟨j,hj⟩ := H
  exact ⟨q*j-h, by linear_combination hj, j, by ring⟩

lemma small_multiple {m l δ : ℤ} (hm : 0<m) (h₁ : -m<l) (h₂ : l<m) (he : l=m*δ) :
    δ=0 := by
  rcases lt_trichotomy δ 0 with hd | hd | hd
  · have := Int.mul_le_mul_of_nonneg_left (show δ ≤ -1 from by omega) hm.le
    nlinarith
  · exact hd
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ δ from by omega) hm.le
    nlinarith

lemma positive_multiple {m l δ : ℤ} (hm : 0<m) (h₁ : 0<l) (h₂ : l<2*m) (he : l=m*δ) :
    δ=1 := by
  have h := small_multiple (δ := δ-1) (l := l-m) hm (by omega) (by omega) (by linear_combination he)
  omega

lemma nonzero_reduction {p C d : ℕ} (hp : p.Prime) (hd : d≤C) {x : ZMod (p^C)}
    (hx : InBlock p C d x) : ZMod.castHom (pow_dvd_pow p hd) (ZMod (p^d)) x ≠ 0 := by
  let π := ZMod.castHom (pow_dvd_pow p hd) (ZMod (p^d))
  obtain ⟨j,hj,u,rfl⟩ := hx
  change π ((p : ZMod (p^C))^j*u) ≠ 0
  rw [map_mul, map_pow, map_natCast]
  intro h
  have hu := u.isUnit.map π
  have he : (p : ZMod (p^d))^j = 0 := hu.mul_right_cancel (by simpa using h :
    (p : ZMod (p^d))^j * π (u : ZMod (p^C)) = 0 * π (u : ZMod (p^C)))
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at he
  exact Nat.not_le_of_gt hj ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp he)

/-- Multiplication by the normalized negative second coefficient walks along
the admissible high digits above each lower coefficient residue. -/
def AngularLifts.sectionOfWidth {p e d n : ℕ} (hp : p.Prime) (hd : d≤n) (he : n≤e)
    (L : AngularLifts ((p : ℤ)^n) ((p : ℤ)^d))
    (b : ZMod (p^(e+n))) (K : (ZMod (p^(e+n)))ˣ) (hb : b+1=(p : ZMod (p^(e+n)))^e*K) :
    BlockSection p (e+n) d b := by
  classical
  let _ : NeZero (p^(e+n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p^d) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let m : ℤ := (p : ℤ)^e
  let q : ℤ := (p : ℤ)^n
  let w : ℤ := (p : ℤ)^d
  let k : ℤ := (K : ZMod (p^(e+n))).val
  let lift (t a : ℤ) := L.lift (k*t) a
  let rep (t a : ℤ) : ℤ := t+m*lift t a
  have hm : 0<m := pow_pos (by exact_mod_cast hp.pos) _
  have hqm : q ∣ m := pow_dvd_pow _ he
  have hwm : w ∣ m := pow_dvd_pow _ (hd.trans he)
  have zero (w : ℤ) : (w : ZMod (p^(e+n)))=0 ↔ m*q∣w := by
    simpa only [m, q, Nat.cast_pow, Nat.cast_mul, pow_add] using ZMod.intCast_zmod_eq_zero_iff_dvd w (p^(e+n))
  have hmq : (m : ZMod (p^(e+n)))*(q : ZMod (p^(e+n))) = 0 := by simpa only [Int.cast_mul] using (zero (m*q)).mpr (dvd_refl _)
  have square : (m : ZMod (p^(e+n)))^2 = 0 := by
    obtain ⟨h,hh⟩ := hqm
    have he := congrArg (Int.cast : ℤ → (ZMod (p^(e+n)))) hh
    push_cast at he
    linear_combination (m : ZMod (p^(e+n)))*he + (h : ZMod (p^(e+n)))*hmq
  have hK : (k : ZMod (p^(e+n))) = (K : ZMod (p^(e+n))) := by simp [k]
  have hB : b = -1+(m : ZMod (p^(e+n)))*(k : ZMod (p^(e+n))) := by
    have he : (m : ZMod (p^(e+n))) = (p : ZMod (p^(e+n)))^e := by simp [m]
    rw [hK,he]
    linear_combination hb
  have walk (j : ℕ) : (-b)^j = 1-(j : ZMod (p^(e+n)))*(m : ZMod (p^(e+n)))*(k : ZMod (p^(e+n))) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,ih,hB]
      push_cast
      linear_combination (j : ZMod (p^(e+n)))*(k : ZMod (p^(e+n)))^2*square
  have eval (u a : ℤ) : b*(rep u a : ZMod (p^(e+n))) = (-u+m*(k*u-lift u a) : ℤ) := by
    change b*((u+m*lift u a : ℤ) : ZMod (p^(e+n))) = _
    rw [hB]
    push_cast
    linear_combination (k : ZMod (p^(e+n)))*(lift u a : ZMod (p^(e+n)))*square
  let E : Set (ZMod (p^(e+n))) := { x | ∃ t a : ℤ, 0<t ∧ t<m ∧ ¬ w∣k*t ∧ x=(rep t a : ZMod (p^(e+n))) }
  have pair : ∀ x ∈ E, ∀ y ∈ E, x+b*y ≠ 0 := by
    rintro _ ⟨t,a,ht₀,htm,ht,rfl⟩ _ ⟨u,c,hu₀,hum,hu,rfl⟩ h
    rw [eval] at h
    have H : m*q ∣ t-u+m*(k*u+lift t a-lift u c) := (zero _).mp (by
      dsimp only [rep] at h
      push_cast at h ⊢
      linear_combination h)
    obtain ⟨δ,hδ,H'⟩ := split_multiple H
    have he := small_multiple hm (by omega) (by omega) hδ
    subst δ
    have he : t=u := by omega
    subst t
    exact L.adjacent (k*u) a c hu (by simpa only [add_zero] using H')
  refine ⟨E, ?_, pair, ?_⟩
  · intro x hx
    let π := ZMod.castHom (pow_dvd_pow p (show d≤e+n from by omega)) (ZMod (p^d))
    let t := (x.val : ℤ)%m
    let a := (x.val : ℤ)/m
    have ht₀ : 0 ≤ t := Int.emod_nonneg _ hm.ne'
    have htm : t<m := Int.emod_lt_of_pos _ hm
    have hxa : t+m*a=(x.val : ℤ) := Int.emod_add_mul_ediv _ _
    have hxc : ((t+m*a : ℤ) : ZMod (p^(e+n))) = x := by rw [hxa]; simp
    have hmq₀ : (m : ZMod (p^d))=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa [w] using hwm)
    have hxt : π x=(t : ZMod (p^d)) := by
      rw [←hxc, map_intCast]
      push_cast
      rw [hmq₀]
      ring
    have hku : IsUnit (k : ZMod (p^d)) := by
      simpa only [←hK, map_intCast] using K.isUnit.map π
    have hreg : ¬ w ∣ k*t := by
      intro bad
      have hz : ((k*t : ℤ) : ZMod (p^d))=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa [w] using bad)
      push_cast at hz
      have ht : (t : ZMod (p^d))=0 := hku.mul_left_cancel (by simpa using hz :
        (k : ZMod (p^d))*(t : ZMod (p^d))=(k : ZMod (p^d))*0)
      exact nonzero_reduction hp (show d≤e+n from by omega) hx (hxt.trans ht)
    have htpos : 0<t := by
      by_contra! hh
      have : t=0 := by omega
      exact hreg (by simp [this])
    obtain ⟨j,u,hu⟩ := L.hits (k*t) a
    let i := (j : ZMod (p^(e+n))).val
    have hi : (i : ZMod (p^(e+n))) = (j : ZMod (p^(e+n))) := ZMod.natCast_zmod_val _
    refine ⟨i,t,a,htpos,htm,hreg,?_⟩
    rw [walk,hi,←hxc]
    change a-lift t a-(k*t)*j=q*u at hu
    have H := congrArg (Int.cast : ℤ → (ZMod (p^(e+n)))) hu
    dsimp only [rep]
    push_cast at H ⊢
    linear_combination (m : ZMod (p^(e+n)))*H + (u : ZMod (p^(e+n)))*hmq - (j : ZMod (p^(e+n)))*(k : ZMod (p^(e+n)))*(a : ZMod (p^(e+n)))*square
  · rintro _ ⟨x,a,hx₀,hxm,hx,rfl⟩ _ ⟨y,b,hy₀,hym,hy,rfl⟩ _ ⟨z,c,hz₀,hzm,hz,rfl⟩
    refine ⟨?_, fun h => pair _ ⟨z,c,hz₀,hzm,hz,rfl⟩ _ ⟨y,b,hy₀,hym,hy,rfl⟩ (by simpa [add_comm] using h), ?_⟩
    · intro h
      have H : m*q ∣ x+z+m*(lift x a+lift z c) := (zero _).mp (by
        dsimp only [rep] at h
        push_cast at h ⊢
        linear_combination h)
      obtain ⟨δ,hδ,H'⟩ := split_multiple H
      have he := positive_multiple hm (by omega) (by omega) hδ
      subst δ
      have hrad : q ∣ k*x+k*z := by
        convert dvd_mul_of_dvd_right hqm k using 1
        linear_combination k*hδ
      exact L.binary (k*x) (k*z) a c hx hrad (by change q ∣ 1+lift x a+lift z c; convert H' using 1; ring)
    · intro h
      rw [eval] at h
      have H : m*q ∣ x+z-y+m*(k*y+lift x a+lift z c-lift y b) := (zero _).mp (by
        dsimp only [rep] at h
        push_cast at h ⊢
        linear_combination h)
      obtain ⟨δ,hδ,H'⟩ := split_multiple H
      have he : δ=0 ∨ δ=1 := by
        by_cases hh : 0<x+z-y
        · exact .inr (positive_multiple hm hh (by omega) hδ)
        · exact .inl (small_multiple hm (by omega) (by omega) hδ)
      have hrad : q ∣ k*x+k*z-k*y := by
        obtain ⟨u,hu⟩ := hqm
        exact ⟨k*u*δ, by linear_combination k*hδ + k*δ*hu⟩
      exact L.triple (k*x) (k*y) (k*z) a b c δ hx hy hz hrad (by omega) (by omega) H'

/-- Angular sections whose modulus and block width agree. -/
def AngularLifts.section {p e d : ℕ} (hp : p.Prime) (hd : d≤e) (L : AngularLifts ((p : ℤ)^d))
    (b : ZMod (p^(e+d))) (K : (ZMod (p^(e+d)))ˣ) (hb : b+1=(p : ZMod (p^(e+d)))^e*K) :
    BlockSection p (e+d) d b :=
  L.sectionOfWidth hp le_rfl hd b K hb

/-- A single pair of digit tables suffices throughout the full two-thirds
range of singleton coefficient exponents. -/
theorem avoids_of_digit_rules {p : ℕ} (hp : p.Prime) (D : DigitRules (p : ℤ)) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0) (hva : vp p a = 0) (hvb : vp p b = 0)
    (hvc : 0 < vp p c) (hscale : 3 * vp p (a+b) ≤ 2 * vp p c) : AvoidsThree a b c 11 := by
  by_cases he : 8 * vp p (a+b) ≤ 5 * vp p c
  · exact avoidsThree_of_one_pos_vp hp (by decide) ha hb hc hab hva hvb hvc he
  let d := (vp p c+2)/3
  have hd : d ≤ vp p (a+b) := by dsimp [d]; omega
  have hd' : vp p (a+b)+d ≤ vp p c := by dsimp [d]; omega
  exact avoids_of_prime_power_sections hp hvc (d := d) le_rfl hd'
    (fun b' K h => ⟨(D.angularLifts hp d).section hp hd b' K h⟩) ha hb hc hab hva hvb rfl rfl

end TruthMines.RadoBoundedness.SingletonTransversals
