module

public import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.RadoBoundedness.PadicColoring

/-!
# Blocks of valuations for singleton prime powers

The successive blocks begin at the ceilings of the multiples of one third
of the singleton exponent. Three blocks give exactly the coefficient shift.
Their maximum width determines which residues require angular tags.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

private def encode (v : ℕ) (t : Fin 3) : Fin 11 :=
  if t.val = 2 then ⟨8 + v % 3, by omega⟩
  else ⟨2 * (v % 4) + t.val, by omega⟩

private theorem same_encode {i j : ℕ} {s t : Fin 3} (h : encode i s = encode j t) :
    s = t ∧ (s = 2 → i % 3 = j % 3) ∧ (s ≠ 2 → i % 4 = j % 4) := by
  have H := congrArg Fin.val h
  by_cases hs : s.val = 2 <;> by_cases ht : t.val = 2
  all_goals simp [encode, hs, ht, Fin.ext_iff] at H ⊢; omega

private lemma min_twice {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (heq : a+b+c=0) :
    (vp p a = vp p b ∧ vp p a ≤ vp p c) ∨
    (vp p a = vp p c ∧ vp p a ≤ vp p b) ∨
    (vp p b = vp p c ∧ vp p b ≤ vp p a) := by
  have bound {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
      (h : x+y = -z) : min (vp p x) (vp p y) ≤ vp p z := by
    have hne : x+y ≠ 0 := by rw [h]; exact neg_ne_zero.mpr hz
    simpa [h, vp_neg] using min_le_vp_add hp hx hy hne
  have := bound ha hb hc (by linarith)
  have := bound hb hc ha (by linarith)
  have := bound hc ha hb (by linarith)
  omega

private lemma normalize {p N : ℕ} (hp : p.Prime) {a b c : ℤ} {i j k m : ℕ}
    (hi : m ≤ i) (hj : m ≤ j) (hk : m ≤ k)
    (h : (p : ℤ)^i * a + (p : ℤ)^j * b + (p : ℤ)^k * c = 0) :
    (p : ZMod (p^N))^(i-m) * (a : ZMod (p^N)) +
      (p : ZMod (p^N))^(j-m) * b + (p : ZMod (p^N))^(k-m) * c = 0 := by
  have hh : (p : ℤ)^(i-m) * a + (p : ℤ)^(j-m) * b + (p : ℤ)^(k-m) * c = 0 := by
    have hmul : (p : ℤ)^m *
        ((p : ℤ)^(i-m) * a + (p : ℤ)^(j-m) * b + (p : ℤ)^(k-m) * c) = 0 := by
      simpa [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi, Nat.add_sub_of_le hj,
        Nat.add_sub_of_le hk] using h
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero))
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod (p^N)) hh

private def block (C v : ℕ) : ℕ := 3*v/C
private def start (C i : ℕ) : ℕ := (i*C+2)/3

private theorem block_shift {C : ℕ} (hC : 0<C) (v : ℕ) : block C (C+v)=3+block C v := by
  simpa only [block, mul_add, Nat.mul_comm 3 C] using Nat.mul_add_div hC 3 (3*v)

private theorem start_shift (C i : ℕ) : start C (3+i)=C+start C i := by
  simp only [start, add_mul, Nat.add_assoc]
  omega

private theorem block_bounds {C : ℕ} (hC : 0<C) (v : ℕ) :
    start C (block C v) ≤ v ∧ v < start C (block C v) + (C+2)/3 := by
  have h₁ := Nat.div_mul_le_self (3*v) C
  have h₂ := Nat.lt_mul_div_succ (3*v) hC
  simp only [Nat.mul_comm C, Nat.add_mul, Nat.one_mul] at h₂
  dsimp [start, block]
  omega

/-- The residues in one valuation block, normalized at its lower endpoint. -/
def InBlock (p C d : ℕ) (x : ZMod (p^C)) : Prop :=
  ∃ j < d, ∃ u : (ZMod (p^C))ˣ, x = (p : ZMod (p^C))^j * u

/-- Angular tags required on one block. The exceptional tag excludes the
two additional binary cancellations and the ternary cancellation. -/
structure BlockTags (p C d : ℕ) (b : ZMod (p^C)) where
  tag : ZMod (p^C) → Fin 3
  pair : ∀ x y, InBlock p C d x → InBlock p C d y → tag x = tag y → x + b*y ≠ 0
  rare : ∀ x y z, InBlock p C d x → InBlock p C d y → InBlock p C d z →
    tag x = 2 → tag y = 2 → tag z = 2 → x+z ≠ 0 ∧ b*y+z ≠ 0 ∧ x+b*y+z ≠ 0

/-- An exceptional set meets each angular orbit and excludes the four
cancellations that involve exceptional entries. -/
structure BlockSection (p C d : ℕ) (b : ZMod (p^C)) where
  exceptional : Set (ZMod (p^C))
  hits : ∀ x, InBlock p C d x → ∃ k : ℕ, (-b)^k*x ∈ exceptional
  pair : ∀ x ∈ exceptional, ∀ y ∈ exceptional, x+b*y ≠ 0
  rare : ∀ x ∈ exceptional, ∀ y ∈ exceptional, ∀ z ∈ exceptional,
    x+z ≠ 0 ∧ b*y+z ≠ 0 ∧ x+b*y+z ≠ 0

/-- Outside the exceptional set, parity of the first hitting time alternates
along every angular orbit. -/
noncomputable def BlockSection.tags {p C d : ℕ} {b : ZMod (p^C)} (S : BlockSection p C d b) :
    BlockTags p C d b := by
  classical
  let hits (x : ZMod (p^C)) := ∃ k : ℕ, (-b)^k*x ∈ S.exceptional
  let idx (x : ZMod (p^C)) := if h : hits x then Nat.find h else 0
  have hit {x : ZMod (p^C)} (hx : InBlock p C d x) : (-b)^(idx x)*x ∈ S.exceptional := by
    have hh := S.hits x hx
    simpa [idx, hits, hh] using Nat.find_spec hh
  have least {x : ZMod (p^C)} (hx : InBlock p C d x) {k : ℕ}
      (hk : (-b)^k*x ∈ S.exceptional) : idx x ≤ k := by
    have hh := S.hits x hx
    simpa [idx, hits, hh] using Nat.find_min' hh hk
  let tag (x : ZMod (p^C)) : Fin 3 := if x ∈ S.exceptional then 2 else ⟨idx x % 2, by omega⟩
  have rare_mem {x : ZMod (p^C)} (h : tag x = 2) : x ∈ S.exceptional := by
    by_contra hn
    have hh := congrArg Fin.val h
    simp [tag, hn] at hh
    omega
  refine ⟨tag, ?_, fun x y z _ _ _ hx hy hz =>
    S.rare x (rare_mem hx) y (rare_mem hy) z (rare_mem hz)⟩
  intro x y hx hy htag heq
  have hxy : x = -b*y := by linear_combination heq
  by_cases hyE : y ∈ S.exceptional
  · exact S.pair x (rare_mem (htag.trans (by simp [tag, hyE]))) y hyE heq
  have hxE : x ∉ S.exceptional := fun h => hyE (rare_mem (htag.symm.trans (by simp [tag, h])))
  have hpos : idx y ≠ 0 := by
    intro h
    exact hyE (by simpa [h] using hit hy)
  have h₁ : idx y ≤ idx x + 1 := least hy (by simpa only [pow_succ, mul_assoc, ← hxy] using hit hx)
  have h₂ : idx x ≤ idx y - 1 := least hx (by
    rw [hxy, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ idx y from by omega)]
    exact hit hy)
  have hh := congrArg Fin.val htag
  simp [tag, hxE, hyE] at hh
  omega

/-- The block tags for a normalized pair colour every triple with the prescribed
singleton exponent, independently of the unit of the third coefficient. -/
theorem avoids_of_block_tags {p C d : ℕ} (hp : p.Prime) (hC : 0<C) (hd : (C+2)/3 ≤ d)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : vp p c = 0)
    {t b' : ZMod (p^C)} (hta : t*a = 1) (htb : t*(b : ZMod (p^C)) = b')
    (g : (ZMod (p^C))ˣ) (htc : t*(c : ZMod (p^C)) = (g : ZMod (p^C))) (T : BlockTags p C d b') :
    AvoidsThree a b ((p : ℤ)^C*c) 11 := by
  classical
  let v (n : ℕ) := n.factorization p
  let I (n : ℕ) := block C (v n)
  let r (n : ℕ) := v n - start C (I n)
  let u (n : ℕ) := p ^ r n * (n / p ^ v n)
  let X (n : ℕ) : ZMod (p^C) :=
    (p : ZMod (p^C)) ^ r n * ↑((g^(I n / 3))⁻¹ * natUnitPart (k := C) hp n)
  have good (n : ℕ) : InBlock p C d (X n) := by
    refine ⟨r n, ?_, _, rfl⟩
    obtain ⟨h₁,h₂⟩ := block_bounds hC (v n)
    dsimp [r,I]
    omega
  have split (n : ℕ) : n = p ^ start C (I n) * u n := by
    have h := (block_bounds hC (v n)).1
    have hn := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    dsimp only [u, r, I]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    exact hn
  have state (n : ℕ) (hn : 0 < n) : (u n : ZMod (p^C)) = ↑(g^(I n/3)) * X n := by
    have he := natUnitPart_val (k := C) hp hn
    dsimp only [u, X]
    rw [Nat.cast_mul, Nat.cast_pow]
    change (p : ZMod (p^C))^r n * ↑(n / p ^ n.factorization p) = _
    rw [← he, Units.val_mul]
    have hh := Units.mul_inv (g^(I n/3))
    linear_combination -((p : ZMod (p^C))^r n * ↑(natUnitPart (k := C) hp n)) * hh
  refine ⟨fun n => encode (I n) (T.tag (X n)), fun x y z hx hy hz hxy hyz heq => ?_⟩
  obtain ⟨htxy, h3xy, h4xy⟩ := same_encode hxy
  obtain ⟨htyz, h3yz, h4yz⟩ := same_encode hyz
  have hpow : vp p ((p : ℤ)^C) = C := by
    rw [← Nat.cast_pow, vp_natCast, hp.factorization_pow, Finsupp.single_eq_same]
  have hpc : (p : ℤ)^C * c ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) hc
  have hmin := min_twice hp (mul_ne_zero ha (Nat.cast_ne_zero.mpr hx.ne'))
    (mul_ne_zero hb (Nat.cast_ne_zero.mpr hy.ne')) (mul_ne_zero hpc (Nat.cast_ne_zero.mpr hz.ne')) heq
  rw [vp_mul ha (Nat.cast_ne_zero.mpr hx.ne'), vp_mul hb (Nat.cast_ne_zero.mpr hy.ne'),
    vp_mul hpc (Nat.cast_ne_zero.mpr hz.ne'), vp_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) hc,
    hva, hvb, hvc, hpow] at hmin
  simp only [zero_add, add_zero, vp_natCast] at hmin
  change (v x = v y ∧ v x ≤ C + v z) ∨ (v x = C + v z ∧ v x ≤ v y) ∨
    (v y = C + v z ∧ v y ≤ v x) at hmin
  have hmins : (I x = I y ∧ I x ≤ 3+I z) ∨ (I x = 3+I z ∧ I x ≤ I y) ∨
      (I y = 3+I z ∧ I y ≤ I x) := by
    have mono : Monotone (block C) := by intro i j hij; unfold block; gcongr
    have hzI := block_shift hC (v z)
    rcases hmin with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
    · exact .inl ⟨congrArg (block C) h, (mono h').trans_eq hzI⟩
    · exact .inr (.inl ⟨(congrArg (block C) h).trans hzI, mono h'⟩)
    · exact .inr (.inr ⟨(congrArg (block C) h).trans hzI, mono h'⟩)
  have hEq : (p : ℤ)^(start C (I x)) * (a * u x) + (p : ℤ)^(start C (I y)) * (b * u y) +
      (p : ℤ)^(start C (3+I z)) * (c * u z) = 0 := by
    have fx := congrArg (fun n : ℕ => (n : ℤ)) (split x)
    have fy := congrArg (fun n : ℕ => (n : ℤ)) (split y)
    have fz := congrArg (fun n : ℕ => (n : ℤ)) (split z)
    push_cast at fx fy fz
    rw [fx, fy, fz] at heq
    rw [start_shift, pow_add]
    linear_combination heq
  let W (m i : ℕ) (s : ZMod (p^C)) := (p : ZMod (p^C))^(start C i - start C m) * (g^(i/3) : (ZMod (p^C))ˣ).val * s
  have sm : Monotone (start C) := by intro i j hij; unfold start; gcongr
  have red (m : ℕ) (hi : m ≤ I x) (hj : m ≤ I y) (hk : m ≤ 3 + I z) :
      W m (I x) (X x) + W m (I y) (b' * X y) + W m (3+I z) (X z) = 0 := by
    have H := normalize (N := C) hp (sm hi) (sm hj) (sm hk) hEq
    push_cast at H
    have H' : (p : ZMod (p^C))^(start C (I x)-start C m) * u x +
        (p : ZMod (p^C))^(start C (I y)-start C m) * (b' * u y) +
        (p : ZMod (p^C))^(start C (3+I z)-start C m) * (↑g * u z) = 0 := by
      linear_combination t * H - (p : ZMod (p^C))^(start C (I x)-start C m)*(u x : ZMod (p^C))*hta -
        (p : ZMod (p^C))^(start C (I y)-start C m)*(u y : ZMod (p^C))*htb -
        (p : ZMod (p^C))^(start C (3+I z)-start C m)*(u z : ZMod (p^C))*htc
    rw [state x hx, state y hy, state z hz] at H'
    have hdiv : (3+I z)/3 = I z / 3 + 1 := by omega
    simpa only [W, hdiv, pow_succ, Units.val_mul, mul_comm, mul_left_comm, mul_assoc] using H'
  have diag (m : ℕ) (s : ZMod (p^C)) : W m m s = ↑(g^(m/3)) * s := by simp [W]
  have vanish (m i : ℕ) (h : m+3 ≤ i) (s : ZMod (p^C)) : W m i s = 0 := by
    have hh : C + start C m ≤ start C i := by
      simpa only [start_shift] using sm (show 3 + m ≤ i from by omega)
    obtain ⟨k,hk⟩ : ∃ k, start C i - start C m = C+k :=
      ⟨start C i-start C m-C, by omega⟩
    simp only [W, hk, pow_add, ← Nat.cast_pow p C, ZMod.natCast_self, zero_mul]
  have cancel (i : ℕ) {s : ZMod (p^C)} (h : (g^(i/3) : (ZMod (p^C))ˣ).val * s = (0 : ZMod (p^C))) : s = 0 :=
    (g^(i/3)).isUnit.mul_left_cancel (by simpa using h : (g^(i/3) : (ZMod (p^C))ˣ).val * s = (g^(i/3) : (ZMod (p^C))ˣ).val * 0)
  have pairXY (hij : I x = I y) (hk : I x+3 ≤ 3+I z) : False := by
    have H := red (I x) le_rfl hij.le (by omega)
    rw [← hij, diag, diag, vanish _ _ hk, add_zero, ← mul_add] at H
    exact T.pair _ _ (good x) (good y) htxy (cancel _ H)
  by_cases hr : T.tag (X x) = 2
  · have hry := htxy.symm.trans hr
    have hrz := htyz.symm.trans hry
    have h1 := h3xy hr
    have h2 := h3yz hry
    obtain ⟨hxz,hyz',hxyz⟩ := T.rare (X x) (X y) (X z) (good x) (good y) (good z) hr hry hrz
    rcases hmins with ⟨hij,hik⟩ | ⟨hik,hij⟩ | ⟨hjk,hji⟩
    · by_cases he : I x = 3+I z
      · have H := red (I x) le_rfl hij.le hik
        rw [← hij, ← he, diag, diag, diag, ← mul_add, ← mul_add] at H
        exact hxyz (cancel _ H)
      · exact pairXY hij (by omega)
    · by_cases he : I x = I y
      · have H := red (I x) le_rfl hij hik.le
        rw [← he, ← hik, diag, diag, diag, ← mul_add, ← mul_add] at H
        exact hxyz (cancel _ H)
      · have H := red (I x) le_rfl hij hik.le
        rw [← hik, diag, diag, vanish _ _ (by omega), add_zero, ← mul_add] at H
        exact hxz (cancel _ H)
    · by_cases he : I x = I y
      · have H := red (I y) hji le_rfl hjk.le
        rw [he, ← hjk, diag, diag, diag, ← mul_add, ← mul_add] at H
        exact hxyz (cancel _ H)
      · have H := red (I y) hji le_rfl hjk.le
        rw [← hjk, diag, diag, vanish _ _ (by omega), zero_add, ← mul_add] at H
        exact hyz' (cancel _ H)
  · have h1 := h4xy hr
    have h2 := h4yz (fun h => hr (htxy.trans h))
    rcases hmins with ⟨hij,hik⟩ | ⟨hik,_⟩ | ⟨hjk,_⟩
    · exact pairXY hij (by omega)
    · omega
    · omega

/-- A section at a smaller modulus pulls back to the modulus of the singleton. -/
def BlockSection.pullback {p C c d : ℕ} (hc : c ≤ C) {b : ZMod (p^C)}
    (S : BlockSection p c d (ZMod.castHom (pow_dvd_pow p hc) (ZMod (p^c)) b)) :
    BlockSection p C d b := by
  let π := ZMod.castHom (pow_dvd_pow p hc) (ZMod (p^c))
  refine ⟨π ⁻¹' S.exceptional, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j,hj,u,rfl⟩ := hx
    have ht : InBlock p c d (π ((p : ZMod (p^C))^j*u)) :=
      ⟨j, hj, Units.map π.toMonoidHom u, by change π _ = _ * π (u : ZMod (p^C)); rw [map_mul, map_pow, map_natCast]⟩
    obtain ⟨k,hk⟩ := S.hits _ ht
    refine ⟨k, ?_⟩
    change π ((-b)^k*_) ∈ S.exceptional
    simpa only [map_mul, map_pow, map_neg] using hk
  · intro x hx y hy h
    exact S.pair _ hx _ hy (by simpa only [map_add, map_mul, map_zero] using congrArg π h)
  · intro x hx y hy z hz
    obtain ⟨hxz,hyz,hxyz⟩ := S.rare _ hx _ hy _ hz
    exact ⟨fun h => hxz (by simpa only [map_add, map_mul, map_zero] using congrArg π h),
      fun h => hyz (by simpa only [map_add, map_mul, map_zero] using congrArg π h),
      fun h => hxyz (by simpa only [map_add, map_mul, map_zero] using congrArg π h)⟩

/-- A family of sections for coefficients congruent to minus one modulo the
indicated prime power works for the original integer coefficients. -/
theorem avoids_of_wide_sections {p C e d n : ℕ} (hp : p.Prime) (hC : 0 < C)
    (hd : (C+2)/3 ≤ d) (hsize : e+n ≤ C)
    (sections : ∀ b' : ZMod (p^(e+n)), ∀ K : (ZMod (p^(e+n)))ˣ,
      b'+1 = (p : ZMod (p^(e+n)))^e * K → Nonempty (BlockSection p (e+n) d b'))
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : vp p c = C) (hsum : vp p (a+b) = e) :
    AvoidsThree a b c 11 := by
  let c₀ := c / ((p^C : ℕ) : ℤ)
  have heqc : c = (p : ℤ)^C * c₀ := by
    simpa [c₀] using eq_pow_mul_ediv ((pow_dvd_iff_le_vp hp hc C).mpr hvc.ge)
  obtain ⟨hcn,hcv⟩ := vp_ediv_pow hp hc (k := C) hvc.ge
  have hc₀ : vp p c₀ = 0 := by simpa [c₀, hvc] using hcv
  let k := (a+b) / ((p^e : ℕ) : ℤ)
  have heqk : a+b = (p : ℤ)^e * k := by
    simpa [k] using eq_pow_mul_ediv ((pow_dvd_iff_le_vp hp hab e).mpr hsum.ge)
  obtain ⟨hkn,hkv⟩ := vp_ediv_pow hp hab (k := e) hsum.ge
  have hk₀ : vp p k = 0 := by simpa [k, hsum] using hkv
  let U := (isUnit_intCast_zmod_of_vp_zero (k := C) hp ha hva).unit
  let V := (isUnit_intCast_zmod_of_vp_zero (k := C) hp hcn hc₀).unit
  let K := (isUnit_intCast_zmod_of_vp_zero (k := C) hp hkn hk₀).unit
  have hU : (U : ZMod (p^C)) = a := IsUnit.unit_spec _
  have hV : (V : ZMod (p^C)) = c₀ := IsUnit.unit_spec _
  have hK : (K : ZMod (p^C)) = k := IsUnit.unit_spec _
  let t : ZMod (p^C) := ↑(U⁻¹)
  have hta : t*a = 1 := by rw [← hU]; exact Units.inv_mul U
  let b' : ZMod (p^C) := t*b
  have heq : b'+1 = (p : ZMod (p^C))^e * ↑(U⁻¹*K) := by
    have hk' := congrArg (Int.cast : ℤ → ZMod (p^C)) heqk
    push_cast at hk'
    rw [Units.val_mul, hK]
    change t*(b : ZMod (p^C))+1 = (p : ZMod (p^C))^e*(t*k)
    linear_combination t*hk' - hta
  let π := ZMod.castHom (pow_dvd_pow p hsize) (ZMod (p^(e+n)))
  obtain ⟨S⟩ := sections (π b') (Units.map π.toMonoidHom (U⁻¹*K)) (by
    change π b' + 1 = (p : ZMod (p^(e+n)))^e * π (↑(U⁻¹*K) : ZMod (p^C))
    simpa only [map_add, map_one, map_mul, map_pow, map_natCast] using congrArg π heq)
  have htc : t*(c₀ : ZMod (p^C)) = (↑(U⁻¹*V) : ZMod (p^C)) := by rw [← hV]; rfl
  rw [heqc]
  exact avoids_of_block_tags hp hC hd ha hb hcn hva hvb hc₀ hta rfl (U⁻¹*V) htc (S.pullback hsize).tags

/-- A section may use the block width itself as the number of angular digits. -/
theorem avoids_of_prime_power_sections {p C e d : ℕ} (hp : p.Prime) (hC : 0 < C)
    (hd : (C+2)/3 ≤ d) (hsize : e+d ≤ C)
    (sections : ∀ b' : ZMod (p^(e+d)), ∀ K : (ZMod (p^(e+d)))ˣ,
      b'+1 = (p : ZMod (p^(e+d)))^e * K → Nonempty (BlockSection p (e+d) d b'))
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : vp p c = C) (hsum : vp p (a+b) = e) :
    AvoidsThree a b c 11 :=
  avoids_of_wide_sections hp hC hd hsize sections ha hb hc hab hva hvb hvc hsum

end TruthMines.RadoBoundedness.SingletonTransversals
