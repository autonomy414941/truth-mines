module

public import TruthMines.Results.StrictStability.Rows
public import Mathlib.Data.Nat.Log

/-! A successor check overlaps consecutive cells. Doubling a position
then exposes both children in a single letter. Position zero is a sentinel. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability.Rows

variable {Q J : Type} {P : Process Q J} {n : ℕ}

def init (P : Process Q J) (c : Cell Q J) :=
  c.first = true ∧ c.last = true ∧ c.state = P.initial ∧ c.token = fun _ => false

structure Wall (P : Process Q J) (n : ℕ) (f : ℕ → Cell Q J) : Prop where
  start : init P (f 1)
  mark (i : ℕ) (hi : 0 < i) : (f i).mark = decide (i < 2^n)
  next (i : ℕ) (hi : 0 < i) : across P (f i) (f (i+1))
  twice (i : ℕ) (hi : 0 < i) : below P (f i) (f (2*i)) (f (2*i+1))

abbrev Letter (Q J : Type) := Bool × Cell Q J × Cell Q J

def rules (P : Process Q J) : Rules (Letter Q J) where
  start a := a.1=true ∧ init P a.2.2
  marked a := a.1 || a.2.1.mark
  next a b := b.1=false ∧ b.2.1=a.2.2 ∧ (a.1=false → across P a.2.1 a.2.2)
  twice a b := a.1=false → below P a.2.1 b.2.1 b.2.2

theorem rules_wall :
    (∃ x, (rules P).Run (2^n) x) ↔ ∃ f, Wall P n f := by
  constructor
  · rintro ⟨x,h⟩
    have link (i : ℕ) : (x (i+1)).2.1 = (x i).2.2 := (h.next i).2.1
    have body (i : ℕ) (hi : 0 < i) : (x i).1=false := by
      cases i with
      | zero => omega
      | succ i => exact (h.next i).1
    refine ⟨fun i => (x i).2.1,?_,?_,?_,?_⟩
    · rw [link 0]
      exact h.start.2
    · intro i hi
      simpa [rules,body i hi] using h.marked i
    · intro i hi
      rw [link]
      exact (h.next i).2.2 (body i hi)
    · intro i hi
      rw [link]
      exact h.twice i (body i hi)
  · rintro ⟨f,h⟩
    refine ⟨fun i => (decide (i=0), f i, f (i+1)),⟨rfl,h.start⟩,?_,?_,?_⟩
    · intro i
      by_cases hi : i=0
      · simp [rules,hi]
      · simpa [rules,hi] using h.mark i (by omega)
    · intro i
      exact ⟨by simp,rfl,fun hi => h.next i (by simp at hi; omega)⟩
    · intro i hi
      exact h.twice i (by simp at hi; omega)

theorem index (t : ℕ) (ht : 0 < t) :
    ∃ r i : ℕ, i < 2^r ∧ t=2^r+i := by
  let r := Nat.log 2 t
  have ha : 2^r ≤ t := Nat.pow_le_of_le_log ht.ne' le_rfl
  have hb : t < 2^(r+1) := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) ht.ne').mp
    (Nat.lt_succ_self _)
  rw [pow_succ] at hb
  exact ⟨r,t-2^r,by omega,by omega⟩

theorem index_log (r i : ℕ) (hi : i < 2^r) :
    Nat.log 2 (2^r+i) = r :=
  Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)

theorem index_lt (r i n : ℕ) (hi : i < 2^r) :
    (2^r+i < 2^n) ↔ r<n := by
  rw [← Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by positivity),index_log r i hi]

def render (P : Process Q J) (n t : ℕ) :=
  paint P n (Nat.log 2 t) (t-2^Nat.log 2 t)

theorem render_at (P : Process Q J) (n r i : ℕ) (hi : i < 2^r) :
    render P n (2^r+i) = paint P n r i := by
  simp [render,index_log r i hi]

theorem render_ok (h : Forever P n) : Wall P n (render P n) where
  start := by simp [init,render,paint,rows]
  mark t ht := by
    obtain ⟨r,i,hi,rfl⟩ := index t ht
    rw [render_at P n r i hi]
    simp [paint,active,index_lt r i n hi]
  next t ht := by
    obtain ⟨r,i,hi,rfl⟩ := index t ht
    rw [render_at P n r i hi]
    exact paint_across h r i _ (fun h₁ => by
      rw [add_assoc,render_at P n r (i+1) (by omega)])
  twice t ht := by
    obtain ⟨r,i,hi,rfl⟩ := index t ht
    rw [render_at P n r i hi, mul_add,← pow_succ',add_assoc,
      render_at P n (r+1) (2*i) (by rw [pow_succ]; omega),
      render_at P n (r+1) (2*i+1) (by rw [pow_succ]; omega)]
    exact paint_below _ _ _ _

/-- The parent determines these fields of the children outright. -/
def Fixed (x y : Cell Q J) : Prop :=
  x.first=y.first ∧ x.last=y.last ∧ x.state=y.state ∧ x.token=y.token

theorem fixed_children {x b c b' c' : Cell Q J} (h : below P x b c)
    (g : below P x b' c') : Fixed b b' ∧ Fixed c c' := by
  unfold below at h g
  dsimp only at h g
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈⟩ := g
  exact ⟨⟨h₁.trans g₁.symm,h₃.trans g₃.symm,h₅.trans g₅.symm,h₇.trans g₇.symm⟩,
    ⟨h₂.trans g₂.symm,h₄.trans g₄.symm,h₆.trans g₆.symm,h₈.trans g₈.symm⟩⟩

variable {f : ℕ → Cell Q J}

theorem Wall.row (h : Wall P n f) (r : ℕ) (base : ∀ i < 2^r,
    Fixed (f (2^r+i)) (paint P n r i)) :
    ∀ i < 2^r, f (2^r+i) = paint P n r i := by
  have links (i : ℕ) (hi : i+1 < 2^r) :
      (f (2^r+(i+1))).prefixSeen = after (f (2^r+i)) ∧
        (f (2^r+(i+1))).present = (f (2^r+i)).present := by
    rw [←add_assoc]
    exact (h.next _ (by positivity)).2.2.2 (by
      rw [(base i (by omega)).2.1]
      simp [paint,hi.ne])
  have pre (i : ℕ) (hi : i < 2^r) :
      (f (2^r+i)).prefixSeen = seen (rows P n r).word i := by
    induction i with
    | zero =>
      rw [(h.next _ (by positivity)).2.1 (by rw [(base _ hi).1]; rfl)]
      funext j
      simp [seen,count]
    | succ i ih =>
      rw [(links i hi).1]
      unfold after
      rw [ih (by omega),(base i (by omega)).2.2.2]
      exact paint_after P n r i
  have all_eq (i : ℕ) (hi : i < 2^r) : (f (2^r+i)).present = (f (2^r+0)).present := by
    induction i with
    | zero => rfl
    | succ i ih => exact (links i hi).2.trans (ih (by omega))
  let m := 2^r-1
  have hlen : 0 < 2^r := by positivity
  have hm : m < 2^r := by unfold m; omega
  have hs : m+1=2^r := by unfold m; omega
  have pres : (f (2^r+m)).present = seen (rows P n r).word (2^r) := by
    rw [(h.next _ (by positivity)).2.2.1 (by rw [(base m hm).2.1]; simp [paint,hs])]
    unfold after
    rw [pre m hm,(base m hm).2.2.2]
    exact (paint_after P n r m).trans (congrArg (seen (rows P n r).word) hs)
  intro i hi
  obtain ⟨a,b,c,d⟩ := base i hi
  have e : (f (2^r+i)).mark = (paint P n r i).mark := by
    rw [h.mark _ (by positivity)]
    simp [paint,active,index_lt _ _ n hi]
  have g : (f (2^r+i)).present = (paint P n r i).present :=
    (all_eq i hi).trans ((all_eq m hm).symm.trans pres)
  have l : (f (2^r+i)).prefixSeen = (paint P n r i).prefixSeen := pre i hi
  exact (by
    generalize f (2^r+i)=u, paint P n r i=v at *
    cases u; cases v; simp_all)

theorem Wall.exact (h : Wall P n f) (r : ℕ) : ∀ i < 2^r, f (2^r+i)=paint P n r i := by
  induction r with
  | zero =>
    apply h.row
    intro i hi
    have : i=0 := by simpa using hi
    subst i
    exact h.start
  | succ r ih =>
    apply h.row
    intro i hi
    rw [pow_succ] at hi
    have hl := ih (i/2) (by omega)
    have hv := h.twice (2^r+i/2) (by positivity)
    rw [hl,mul_add,←pow_succ',add_assoc] at hv
    have hc := fixed_children hv (paint_below P n r (i/2))
    rcases Nat.mod_two_eq_zero_or_one i with h₀|h₁
    · convert hc.1 using 2 <;> congr 1 <;> omega
    · convert hc.2 using 2 <;> congr 1 <;> omega

theorem rows_iff (P : Process Q J) (n : ℕ) :
    (∃ x, (rules P).Run (2^n) x) ↔ Forever P n := by
  rw [rules_wall]
  constructor
  · rintro ⟨f,h⟩ r
    have hx := (h.next (2^r+0) (by positivity)).1
    rw [h.exact r 0 (by positivity)] at hx
    exact hx
  · exact fun h => ⟨render P n,render_ok h⟩

end TruthMines.Results.StrictStability.Rows
