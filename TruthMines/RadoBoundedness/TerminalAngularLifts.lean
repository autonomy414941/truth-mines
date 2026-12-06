import TruthMines.RadoBoundedness.TerminalCarryTable
import TruthMines.RadoBoundedness.AngularBlockSections

/-!
# Extending the finite carry check to all powers of three and five

The buffer holds the last two ternary digits or the last quinary digit.
Each internal step discards one low digit. A simultaneous cancellation
would give a path to a forbidden terminal state.
-/

set_option autoImplicit false
namespace TruthMines.RadoBoundedness.TerminalSection

private theorem pp (b : Base) : 0<b.p := by cases b <;> decide
private theorem qp (b : Base) : 0<b.q := by cases b <;> decide
private theorem qpow (b : Base) : b.q=b.p^b.extra := by cases b <;> decide
private theorem residue (m x : ℤ) (hm : 0<m) : x%m ∈ digits m :=
  in_digits (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm)

private def digit (b : Base) (last : Bool) (f : Flag) (x a : ℤ) :=
  output b last f (x%b.q) (if last then 0 else (x/b.q)%b.p) (a%(if last then b.q else b.p))

def lift (b : Base) : ℕ → Flag → ℤ → ℤ → ℤ
  | 0,f,x,a => digit b true f x a
  | n+1,f,x,a => digit b false f x a+b.p*lift b n (f.advance (x%b.p)) (x/b.p) (a/b.p)

private theorem digit_mem (b : Base) (last : Bool) (f : Flag) (x a : ℤ) :
    digit b last f x a ∈ options b last f (x%b.q) (if last then 0 else (x/b.q)%b.p) := by
  exact output_mem _ _ _ _ _ _ (residue _ _ (by cases last <;> simp [pp,qp]))

private theorem digit_range (b : Base) (last : Bool) (f : Flag) (x a : ℤ) :
    0≤digit b last f x a ∧ digit b last f x a < (if last then b.q else b.p) := by
  have hm : 0<(if last then b.q else b.p) := by cases last <;> simp [pp,qp]
  exact output_bounds _ _ _ _ _ _ (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm)

private theorem buffer_shift (b : Base) (x : ℤ) :
    shift b (x%b.q) ((x/b.q)%b.p) = (x/b.p)%b.q := by
  cases b <;> simp only [shift, Base.p, Base.q] <;> omega

private theorem drop_comm (b : Base) (x : ℤ) : x/b.q/b.p=x/b.p/b.q := by
  cases b <;> simp only [Base.p,Base.q] <;> omega

private theorem low (b : Base) (x : ℤ) : (x%b.q)%b.p=x%b.p := by
  cases b <;> simp only [Base.p,Base.q] <;> omega

private theorem divide_carry {p m t w s : ℤ} (hp : 0<p) (hw : 0≤w) (hw' : w<p)
    (h : p*m ∣ t-w+p*s) : t%p=w ∧ m ∣ t/p+s := by
  obtain ⟨j,hj⟩ := h
  have H : t = w+p*(m*j-s) := by linear_combination hj
  have W : w%p=w := Int.emod_eq_of_lt hw hw'
  have W' : w/p=0 := Int.ediv_eq_zero_of_lt hw hw'
  constructor
  · rw [H,Int.add_mul_emod_self_left,W]
  · refine ⟨j,?_⟩
    rw [H,Int.add_mul_ediv_left _ _ hp.ne',W']
    ring

private theorem guard_step (b : Base) (f : Flag) (x : ℤ) (n : ℕ)
    (h : f=.fresh → ¬b.p^(n+1)∣x) : f.advance (x%b.p)=.fresh → ¬b.p^n∣x/b.p := by
  intro eqn hd
  have hh : f=.fresh ∧ x%b.p=0 := by
    cases f <;> simp_all [Flag.advance]
  apply h hh.1
  obtain ⟨j,hj⟩ := hd
  refine ⟨j,?_⟩
  have H := Int.emod_add_mul_ediv x b.p
  rw [hh.2,hj] at H
  rw [pow_succ]
  linear_combination -H

private def buffer (b : Base) (x y z : ℤ) : LowDigits := ⟨x%b.q,y%b.q,z%b.q⟩

private theorem no_path (b : Base) (n : ℕ) (l : Layer) (x y z a c v : ℤ)
    (R : reachable b l (buffer b x y z)=true)
    (ax : l.a=.absent → x=0) (ay : l.b=.absent → y=0) (az : l.c=.absent → z=0)
    (gx : l.a=.fresh → ¬b.p^n∣x) (gy : l.b=.fresh → ¬b.p^n∣y) (gz : l.c=.fresh → ¬b.p^n∣z)
    (I : b.p^n ∣ l.k+x/b.q+z/b.q-y/b.q) :
    ¬ b.q*b.p^n ∣ l.h+y+lift b n l.a x a+lift b n l.c z c-lift b n l.b y v := by
  intro O
  induction n generalizing l x y z a c v with
  | zero =>
    have A := terminal R (fun hf => gx hf (by simp)) (fun hf => gy hf (by simp)) (fun hf => gz hf (by simp))
      (digit_mem b true l.a x a) (digit_mem b true l.c z c) (digit_mem b true l.b y v)
    apply A
    change (l.h+(y%b.q)%b.q+digit b true l.a x a+digit b true l.c z c)%b.q=digit b true l.b y v
    simp only [Int.emod_emod]
    simp only [pow_zero,mul_one,lift] at O
    obtain ⟨j,hj⟩ := O
    have ht : l.h+y%b.q+digit b true l.a x a+digit b true l.c z c =
        digit b true l.b y v+b.q*(j-y/b.q) := by
      linear_combination hj+(Int.emod_add_mul_ediv y b.q)
    rw [ht,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (digit_range b true l.b y v).1 (digit_range b true l.b y v).2
  | succ n ih =>
    let d := buffer b x y z
    let X := x/b.q
    let Y := y/b.q
    let Z := z/b.q
    have Hi : b.p*b.p^n ∣ (l.k+X%b.p+Z%b.p-Y%b.p)+b.p*(X/b.p+Z/b.p-Y/b.p) := by
      rw [mul_comm,←pow_succ]
      convert I using 1
      dsimp [X,Y,Z]
      linear_combination (Int.emod_add_mul_ediv (x/b.q) b.p)+(Int.emod_add_mul_ediv (z/b.q) b.p)-(Int.emod_add_mul_ediv (y/b.q) b.p)
    obtain ⟨ei,ci⟩ := divide_carry (pp b) (Int.emod_nonneg Y (pp b).ne') (Int.emod_lt_of_pos Y (pp b)) Hi
    let u := digit b false l.a x a
    let w := digit b false l.b y v
    let t := digit b false l.c z c
    let l' := newLayer b l d ((l.k+X%b.p+Z%b.p)/b.p) ((l.h+y%b.p+u+t)/b.p)
    let upper := y/b.p+lift b n l'.a (x/b.p) (a/b.p)+lift b n l'.c (z/b.p) (c/b.p)-lift b n l'.b (y/b.p) (v/b.p)
    have Ho : b.p*(b.q*b.p^n) ∣ (l.h+y%b.p+u+t-w)+b.p*upper := by
      rw [show b.p*(b.q*b.p^n)=b.q*b.p^(n+1) by ring]
      convert O using 1
      simp only [upper,l',newLayer,d,buffer,low,lift,u,w,t]
      linear_combination Int.emod_add_mul_ediv y b.p
    obtain ⟨eo,co⟩ := divide_carry (pp b) (digit_range b false l.b y v).1 (digit_range b false l.b y v).2 Ho
    have rr := step R (residue b.p X (pp b)) (residue b.p Z (pp b)) ei
      (fun hf => by simp [X,ax hf]) (fun hf => by simp [Y,ay hf]) (fun hf => by simp [Z,az hf])
      (digit_mem b false l.a x a) (digit_mem b false l.c z c) (digit_mem b false l.b y v)
      (by simpa only [buffer,low] using eo)
    have rr' : reachable b l' (buffer b (x/b.p) (y/b.p) (z/b.p))=true := by
      simpa only [l',d,buffer,newLayer,X,Y,Z,buffer_shift,low,u,t] using rr
    have absent (f : Flag) (j : ℤ) : f.advance j=.absent → f=.absent := by
      cases f <;> simp [Flag.advance] <;> split_ifs <;> simp
    apply ih l' (x/b.p) (y/b.p) (z/b.p) (a/b.p) (c/b.p) (v/b.p) rr'
    · intro hf; simp [ax (absent _ _ hf)]
    · intro hf; simp [ay (absent _ _ hf)]
    · intro hf; simp [az (absent _ _ hf)]
    · simpa only [l',newLayer,d,buffer,low] using guard_step b l.a x n gx
    · simpa only [l',newLayer,d,buffer,low] using guard_step b l.b y n gy
    · simpa only [l',newLayer,d,buffer,low] using guard_step b l.c z n gz
    · convert ci using 1 <;> dsimp only [l',newLayer,X,Y,Z] <;> rw [drop_comm,drop_comm,drop_comm] <;> ring
    · convert co using 1 <;> dsimp only [l',newLayer,upper] <;> ring

private theorem conflict (b : Base) (n : ℕ) (f g : Flag) (x y z a c v h : ℤ)
    (ax : f=.absent → x=0) (ay : g=.absent → y=0)
    (gx : f=.fresh → ¬b.p^n∣x) (gy : g=.fresh → ¬b.p^n∣y) (gz : ¬b.p^n∣z)
    (mode : (f=.absent ∧ g=.fresh ∧ h=0) ∨ (f=.fresh ∧ g=.absent ∧ h=1) ∨
      (f=.fresh ∧ g=.fresh ∧ (h=0 ∨ h=1)))
    (I : b.q*b.p^n ∣ x+z-y) :
    ¬b.q*b.p^n ∣ h+y+lift b n f x a+lift b n .fresh z c-lift b n g y v := by
  have full : b.q*b.p^n ∣ (x%b.q+z%b.q-y%b.q)+b.q*(x/b.q+z/b.q-y/b.q) := by
    convert I using 1
    linear_combination (Int.emod_add_mul_ediv x b.q)+(Int.emod_add_mul_ediv z b.q)-(Int.emod_add_mul_ediv y b.q)
  obtain ⟨E,K⟩ := divide_carry (qp b) (Int.emod_nonneg y (qp b).ne') (Int.emod_lt_of_pos y (qp b)) full
  have R := start (B:=b) (residue b.q x (qp b)) (residue b.q z (qp b)) E
    (fun hf => by simp [ax hf]) (fun hf => by simp [ay hf]) mode
  exact no_path b n _ x y z a c v R ax ay (by simp) gx gy (fun _ => gz) (by convert K using 1; ring)

private theorem absent_lift (b : Base) (n : ℕ) (x a : ℤ) : lift b n .absent x a=0 := by
  induction n generalizing x a with
  | zero => simp [lift,digit,output]
  | succ n ih => simp [lift,digit,output,Flag.advance,ih]

private theorem hits (b : Base) (n : ℕ) (x a : ℤ) : ∃ j : ℤ, b.q*b.p^n ∣ a-lift b n .fresh x a-x*j := by
  induction n generalizing x a with
  | zero =>
    refine ⟨0,a/b.q,?_⟩
    simp only [lift,digit,output,reduceCtorEq,ite_false,ite_true,true_or,eq_self,and_self,pow_zero,mul_one,mul_zero,sub_zero]
    linear_combination -(Int.emod_add_mul_ediv a b.q)
  | succ n ih =>
    by_cases hd : b.p ∣ x
    · have hz := Int.emod_eq_zero_of_dvd hd
      obtain ⟨j,k,hk⟩ := ih (x/b.p) (a/b.p)
      refine ⟨j,k,?_⟩
      simp only [lift,digit,output,reduceCtorEq,ite_false,low,hz,Flag.advance,ne_eq,not_true_eq_false,
        and_false,ite_true,eq_self,false_or,and_self,Bool.false_eq_true,pow_succ]
      have decomp : b.p*(x/b.p)=x := by simpa only [hz,zero_add] using Int.emod_add_mul_ediv x b.p
      linear_combination b.p*hk - (Int.emod_add_mul_ediv a b.p) + j*decomp
    · have primeNat : b.p.toNat.Prime := by cases b <;> decide
      have cast : (b.p.toNat : ℤ)=b.p := by cases b <;> decide
      have cop : IsCoprime b.p x := by
        apply Int.isCoprime_iff_gcd_eq_one.mpr
        change b.p.natAbs.Coprime x.natAbs
        have pa : b.p.natAbs=b.p.toNat := by cases b <;> decide
        rw [pa]
        exact primeNat.coprime_iff_not_dvd.mpr (fun h => hd (cast ▸ Int.natCast_dvd.mpr h))
      obtain ⟨v,w,hw⟩ := cop.pow_left (m:=b.extra+(n+1))
      rw [pow_add,←qpow] at hw
      let L := a-lift b (n+1) .fresh x a
      exact ⟨w*L,v*L,by dsimp [L]; linear_combination -(a-lift b (n+1) .fresh x a)*hw⟩

open SingletonTransversals

/-- At three and five, reserving the terminal digits gives angular lifts
for every block width. -/
def angularLifts (b : Base) (n : ℕ) : AngularLifts (b.p^(n+b.extra)) (b.p^n) := by
  rw [pow_add,←qpow,mul_comm]
  refine ⟨lift b n .fresh,hits b n,?_,?_,?_⟩
  · intro x a c hx
    have H := conflict b n .absent .fresh 0 x x 0 a c 0 (by simp) (by simp) (by simp)
      (fun _ => hx) hx (.inl ⟨rfl,rfl,rfl⟩) (by simp)
    simpa only [zero_add,absent_lift,add_zero] using H
  · intro x z a c hx h
    have hz : ¬b.p^n∣z := by
      intro hz
      have hxz := dvd_trans (dvd_mul_left (b.p^n) b.q) h
      exact hx (by simpa using dvd_sub hxz hz)
    have H := conflict b n .fresh .absent x 0 z a c 0 1 (by simp) (by simp)
      (fun _ => hx) (by simp) hz (.inr (.inl ⟨rfl,rfl,rfl⟩)) (by simpa using h)
    simpa only [add_zero,absent_lift,sub_zero] using H
  · intro x y z a c v h hx hy hz E h₀ h₁
    have H := conflict b n .fresh .fresh x y z a v c h (by simp) (by simp)
      (fun _ => hx) (fun _ => hy) hz (.inr (.inr ⟨rfl,rfl,by omega⟩)) E
    convert H using 2 <;> ring

/-- An extra terminal digit at five, or two at three, gives eleven colours
when the opposite pair valuation and the angular width fit below the
singleton coefficient valuation. -/
theorem avoids_of_terminal_digits (B : Base) {p : ℕ} (hp : p.Prime) (hs : (p : ℤ)=B.p)
    {a b c : ℤ} (hn : NonRadoThree a b c) (ha : vp p a=0) (hb : vp p b=0)
    (hc : 0<vp p c) (hscale : 3*(vp p (a+b)+B.extra) ≤ 2*vp p c) : AvoidsThree a b c 11 := by
  by_cases he : 8*vp p (a+b) ≤ 5*vp p c
  · exact avoidsThree_of_one_pos_vp hp (by decide) hn.h₁ hn.h₂ hn.h₃ hn.h₁₂ ha hb hc he
  let d := (vp p c+2)/3
  have hfit : d+B.extra ≤ vp p (a+b) := by
    dsimp [d]
    cases B <;> simp only [Base.extra] at * <;> omega
  have hsize : vp p (a+b)+(d+B.extra) ≤ vp p c := by dsimp [d]; omega
  have L : AngularLifts ((p : ℤ)^(d+B.extra)) ((p : ℤ)^d) := hs ▸ angularLifts B d
  exact avoids_of_wide_sections hp hc (d := d) (n := d+B.extra) le_rfl hsize
    (fun b' K h => ⟨L.sectionOfWidth hp (Nat.le_add_right ..) hfit b' K h⟩)
    hn.h₁ hn.h₂ hn.h₃ hn.h₁₂ ha hb rfl rfl

end TruthMines.RadoBoundedness.TerminalSection
