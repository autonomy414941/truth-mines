import TruthMines.RadoBoundedness.CubicRatioColouring

/-!
# Certificates for first-digit colourings

A row gives a normalized coefficient pair and four bits for the colour of
each nonzero residue. The verifier checks the equation within each colour,
allowing zero in every class. Permuting or scaling its coefficients preserves
this check, so one row suffices per projective permutation orbit.
-/

set_option autoImplicit false
namespace TruthMines.RadoBoundedness.AuxiliaryDigitCertificate

/-- A colouring of the nonzero residues for the coefficients `(1,b,c)`. -/
structure Row where
  b : ℕ
  c : ℕ
  digits : ℕ
  deriving Inhabited

private def colour (digits n : ℕ) : Fin 11 :=
  ⟨((digits >>> (4*(n-1)))%16)%11, Nat.mod_lt _ (by decide)⟩

private def block (p digits i : ℕ) : List ℕ :=
  0 :: ((List.range p).filter fun n => n != 0 && (colour digits n).val == i)

private def safeBlock (p b c : ℕ) (D : List ℕ) : Bool :=
  let neg := D.map fun u => (p-u%p)%p
  D.all fun v => D.all fun w => (v==0 && w==0) || !neg.contains ((b*v+c*w)%p)

/-- Checks all eleven zero-padded digit classes for a single row. -/
def safeRow (p : ℕ) (r : Row) : Bool :=
  (List.range 11).all fun i => safeBlock p r.b r.c (block p r.digits i)

/-- A row together with its checked digit classes. -/
structure CheckedRow (p : ℕ) where
  row : Row
  checked : safeRow p row = true

private def Safe {p : ℕ} (a b c : ZMod p) : Prop :=
  ∃ f : ZMod p → Fin 11, ∀ i x y z,
    (x=0 ∨ f x=i) → (y=0 ∨ f y=i) → (z=0 ∨ f z=i) →
    (x≠0 ∨ y≠0 ∨ z≠0) → a*x+b*y+c*z ≠ 0

private theorem safe_of_row {p : ℕ} [NeZero p] {r : Row} (h : safeRow p r=true) :
    Safe (1 : ZMod p) r.b r.c := by
  let f (x : ZMod p) := colour r.digits x.val
  refine ⟨f,?_⟩
  intro i x y z hx hy hz hn h₀
  have mem {t : ZMod p} (ht : t=0 ∨ f t=i) : t.val ∈ block p r.digits i.val := by
    by_cases e : t=0
    · simp [e,block]
    · have H := congrArg Fin.val (ht.resolve_left e)
      have hval : t.val ≠ 0 := by simpa using e
      simp [block,hval,f] at H ⊢
      exact ⟨t.val_lt,H⟩
  simp only [safeRow,List.all_eq_true,List.mem_range] at h
  have h' := h i.val i.isLt
  simp only [safeBlock,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at h'
  rcases h' y.val (mem hy) z.val (mem hz) with ⟨hy0,hz0⟩ | missing
  · have Y : y=0 := by simpa using hy0
    have Z : z=0 := by simpa using hz0
    simp [Y,Z] at h₀
    simp [h₀,Y,Z] at hn
  · apply Bool.noConfusion ((List.contains_iff_mem.mpr ?_).symm.trans missing)
    apply List.mem_map.mpr
    refine ⟨x.val,mem hx,?_⟩
    have E : -x = ↑(r.b*y.val+r.c*z.val) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      linear_combination -h₀
    simpa only [ZMod.neg_val',ZMod.val_natCast,Nat.mod_eq_of_lt x.val_lt] using congrArg ZMod.val E

private theorem swapFirst {p : ℕ} {a b c : ZMod p} (h : Safe a b c) : Safe b a c := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i y x z hy hx hz (by tauto) ?_⟩
  linear_combination e

private theorem swapLast {p : ℕ} {a b c : ZMod p} (h : Safe a b c) : Safe a c b := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i x z y hx hz hy (by tauto) ?_⟩
  linear_combination e

private theorem unscale {p : ℕ} {a b c k : ZMod p} (h : Safe (k*a) (k*b) (k*c)) :
    Safe a b c := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i x y z hx hy hz hn ?_⟩
  linear_combination k*e

private def matchesOrder (p b c u v w : ℕ) : Bool :=
  (u*b)%p == v%p && (u*c)%p == w%p

private def matchesRow (p b c : ℕ) (r : Row) : Bool :=
  matchesOrder p b c 1 r.b r.c || matchesOrder p b c 1 r.c r.b ||
  matchesOrder p b c r.b 1 r.c || matchesOrder p b c r.b r.c 1 ||
  matchesOrder p b c r.c 1 r.b || matchesOrder p b c r.c r.b 1

private theorem from_order {p b c u v w : ℕ} [NeZero p] (h : matchesOrder p b c u v w=true)
    (H : Safe (u : ZMod p) v w) : Safe (1 : ZMod p) b c := by
  simp only [matchesOrder,Bool.and_eq_true,beq_iff_eq] at h
  have eqn {i j : ℕ} (e : i%p=j%p) : (i : ZMod p)=j :=
    ZMod.val_injective p (by simpa only [ZMod.val_natCast] using e)
  have e := eqn h.1
  have e' := eqn h.2
  push_cast at e e'
  apply unscale (k := (u : ZMod p))
  simpa only [mul_one,e,e'] using H

private theorem from_row {p b c : ℕ} [NeZero p] {r : Row} (check : safeRow p r=true)
    (m : matchesRow p b c r=true) : Safe (1 : ZMod p) b c := by
  have H := safe_of_row check
  simp only [matchesRow,Bool.or_eq_true] at m
  rcases m with (((((m|m)|m)|m)|m)|m)
  · exact from_order m (by simpa using H)
  · exact from_order m (by simpa using swapLast H)
  · exact from_order m (by simpa using swapFirst H)
  · exact from_order m (by simpa using swapLast (swapFirst H))
  · exact from_order m (by simpa using swapFirst (swapLast H))
  · exact from_order m (by simpa using swapFirst (swapLast (swapFirst H)))

private def select {p : ℕ} (rows : Array (CheckedRow p)) (h : 0<rows.size) (hints : Array ℕ) (b c : ℕ) : Fin rows.size :=
  ⟨(((hints[b]?.getD 0) >>> (11*c))%2048)%rows.size,Nat.mod_lt _ h⟩

/-- Checks the projective orbit hint for each third coefficient, with the
second coefficient fixed. -/
def coversAt (p : ℕ) (rows : Array (CheckedRow p)) (h : 0<rows.size) (hints : Array ℕ) (b : ℕ) : Bool :=
  (List.range p).all fun c =>
    (b*c*(1+b)*(1+c)*(b+c)*(1+b+c))%p == 0 ||
      matchesRow p b c rows[select rows h hints b c].row

/-- Each normalized pair is degenerate or belongs to a checked orbit. -/
def covers (p : ℕ) (rows : Array (CheckedRow p)) (h : 0<rows.size) (hints : Array ℕ) : Bool :=
  (List.range p).all (coversAt p rows h hints)

/-- Separate kernel checks at each second coefficient certify the full table. -/
theorem covers_of_each {p : ℕ} {rows : Array (CheckedRow p)} {h : 0<rows.size} {hints : Array ℕ}
    (H : ∀ b : Fin p, coversAt p rows h hints b.val=true) : covers p rows h hints=true := by
  apply List.all_eq_true.mpr
  intro b hb
  exact H ⟨b,List.mem_range.mp hb⟩

/-- Kernel-checked rows and projective coverage prove the auxiliary prime criterion. -/
theorem avoids_of_tables {p : ℕ} (hp : p.Prime) (rows : Array (CheckedRow p)) (nr : 0<rows.size)
    (hints : Array ℕ)
    (cover : covers p rows nr hints=true) {a b c : ℤ}
    (good : ¬(p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c)) : AvoidsThree a b c 11 := by
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b/A
  let C : ZMod p := c/A
  have prod : A*(b : ZMod p)*c*(A+b)*(A+c)*(b+c)*(A+b+c) ≠ 0 := by
    intro H
    apply good
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact H
  have ha : A ≠ 0 := by intro H; simp [H] at prod
  have hb : B*A=b := div_mul_cancel₀ _ ha
  have hc : C*A=c := div_mul_cancel₀ _ ha
  have h : (B.val*C.val*(1+B.val)*(1+C.val)*(B.val+C.val)*(1+B.val+C.val)) % p ≠ 0 := by
    intro h₀
    apply prod
    rw [←hb,←hc]
    have e := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h₀)
    push_cast at e
    simp only [ZMod.natCast_zmod_val] at e
    linear_combination A^7*e
  simp only [covers,coversAt,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at cover
  have m := (cover B.val B.val_lt C.val C.val_lt).resolve_left h
  obtain ⟨f,H⟩ := from_row (rows[select rows nr hints B.val C.val].checked) m
  apply avoidsThree_of_first_digit hp f
  intro i x y z hx hy hz hn eqn
  apply H i x y z hx hy hz hn
  simp only [ZMod.natCast_zmod_val,one_mul]
  apply (mul_eq_zero.mp (show (x+B*y+C*z)*A=0 from ?_)).resolve_right ha
  change A*x+(b : ZMod p)*y+(c : ZMod p)*z=0 at eqn
  rw [←hb,←hc] at eqn
  linear_combination eqn

end TruthMines.RadoBoundedness.AuxiliaryDigitCertificate
