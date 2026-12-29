module

public import Mathlib.Data.Nat.Bits

/-!
# Pure nine-orbit: overlap choices

A marked start i means that the neighboring rows at i,i+1 have a common
target. Three starts spaced by three are prohibited. Up to a cyclic relabeling
every remaining mask either permits one of three concrete sets of six disjoint
anchor rows, or is one of the six exceptional terminal configurations below.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine

def nine : List Nat := List.range 9
def bit (s i : Nat) : Bool := s.testBit i
def rotate9 (s k : Nat) : Nat :=
  ((s <<< (k%9)) ||| (s >>> (9-k%9))) &&& 511

def consistent (h : Nat) : Bool := (h &&& rotate9 h 3 &&& rotate9 h 6) == 0
def weight9 (s : Nat) : Nat := nine.countP fun i => bit s i
def safeSix (h s : Nat) : Bool :=
  s < 512 && weight9 s == 6 && (s &&& rotate9 s 8 &&& h) == 0

def sixCandidates : List Nat := [469,349,437]
def hardMasks : List Nat := [85,87,117,119,171,175]
def alternative (h : Nat) : Bool :=
  hardMasks.contains h || sixCandidates.any (safeSix h)

def masksOK : Bool := (List.range 512).all fun h =>
  !consistent h || nine.any fun k => alternative (rotate9 h k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem masks_checked : masksOK=true := by decide

/-- No estimate for the exceptional six masks is hidden in this dichotomy. -/
theorem mask_dichotomy {h : Nat} (hsize : h<512) (hc : consistent h=true) :
    ∃ k<9, rotate9 h k ∈ hardMasks ∨ ∃ s ∈ sixCandidates, safeSix (rotate9 h k) s=true := by
  have hh := List.all_eq_true.mp masks_checked h (List.mem_range.mpr hsize)
  have ex : (nine.any fun k => alternative (rotate9 h k))=true := by simpa [hc] using hh
  obtain ⟨k,hk,hq⟩ := List.any_eq_true.mp ex
  refine ⟨k,List.mem_range.mp hk,?_⟩
  simpa [alternative,List.any_eq_true] using hq

/-- Maximum row incidences can be checked by searching for cap+1 simultaneous
rows. For any specified anchor-input set P and tested terminal rows T, the
largest possible anchor-output set consists of anchors outside all forbidden
four-step predecessor balls. If this largest set cannot work, no subset can. -/
structure TerminalData where
  h : Nat
  ball4 : List Nat
  ball5 : List Nat

def mask (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0
def submask (s t : Nat) : Bool := (s &&& t)==s
def pair (i : Nat) : Nat := (1 <<< i) ||| (1 <<< ((i+1)%9))
def starts (h : Nat) : List Nat := nine.filter (bit h)
def terminals (h : Nat) : List (Nat × Nat) :=
  (starts h).zipIdx.map fun (i,k) => (k+9,i)
def ambientSize (h : Nat) : Nat := 9+(starts h).length

/-- The arcs forced between nine anchors and the chosen terminal of each
double-input class. Indices 0 through 8 are the directed anchor cycle. -/
def skeleton (h v : Nat) : Nat :=
  (if v<9 then 1 <<< ((v+1)%9) else 0) |||
    mask ((terminals h).flatMap fun (k,i) =>
      (if v=i ∨ v=(i+1)%9 then [k] else []) ++
      (if v=k then [(i+2)%9,(i+3)%9] else []))

def ball (rows : List Nat) (start : Nat) : Nat → Nat
  | 0 => 1 <<< start
  | n+1 =>
    let r := ball rows start n
    (rows.zipIdx.foldl (fun z (row,k) => if bit r k then z ||| row else z) r)

def ballsOK (c : TerminalData) : Bool :=
  let rows := (List.range (ambientSize c.h)).map (skeleton c.h)
  nine.all fun i => c.ball4[i]? == some (ball rows i 4) &&
                    c.ball5[i]? == some (ball rows i 5)

def cap (h : Nat) : Nat := if h=171 || h=175 then 2 else 1
def chosen (h : Nat) : List Nat :=
  if h=171 then (List.range (ambientSize h)).filter (fun k => k != 9)
  else if h=175 then (List.range (ambientSize h)).filter (fun k => k != 2 && k != 11)
  else [0,3,4,7,8] ++ ((terminals h).filter (fun (_,i) => i==0 || i==4)).map Prod.fst

def selections : List Nat → Nat → List Nat
  | _,0 => [0]
  | [],_+1 => []
  | i::is,k+1 => ((selections is k).map (· ||| (1 <<< i))) ++ selections is (k+1)

def stableFours : List Nat := nine.map (rotate9 85)
def inputProfiles (h : Nat) : List Nat :=
  [0] ++ nine.map (fun i => 1 <<< i) ++ (starts h).map pair

/-- Overestimate of the rows that may hit the anchor at q. -/
def possibleAnchorColumn (c : TerminalData) (q : Nat) : Nat :=
  (1 <<< ((q+8)%9)) ||| mask (((terminals c.h).filter (fun (k,i) =>
    [2,3,4].contains ((q+9-i)%9) && !bit (c.ball5[q]?.getD 0) k)).map Prod.fst)

def terminalPart (X : Nat) : Nat := X-(X &&& 511)

def maximalOutputs (c : TerminalData) (P T : Nat) : Nat :=
  mask (nine.filter fun q => (c.ball4[q]?.getD 0 &&& (P ||| T)) == 0)

/-- There is no non-anchor target with profile P hit by every selected row in X. -/
def excludeOutside (c : TerminalData) (X P : Nat) : Bool :=
  if !submask (X &&& 511) P then true
  else if (terminals c.h).any (fun (k,i) => bit (terminalPart X) k && P==pair i) then true
  else
    let Q := maximalOutputs c P (terminalPart X)
    Q==0 || !submask (rotate9 P 2) Q || stableFours.any (fun a => (a &&& (P|||Q)) == 0)

def familyOK (c : TerminalData) (X : Nat) : Bool :=
  (nine.all fun q => !submask X (possibleAnchorColumn c q)) &&
  ((inputProfiles c.h).all fun P => excludeOutside c X P)

def terminalCertificate (c : TerminalData) : Bool :=
  let R := chosen c.h
  ballsOK c && (R.eraseDups.length == R.length) && (R.all (· < ambientSize c.h)) &&
    (6*cap c.h < R.length) && (selections R (cap c.h+1)).all (familyOK c)

def configuration85 : TerminalData := ⟨85,
  [3647,3710,7420,7672,6641,7139,5071,5007,1823],
  [3839,7934,7677,7673,7155,7151,6111,6047,3903]⟩
def configuration87 : TerminalData := ⟨87,
  [7743,7934,15612,14840,12785,13283,10191,10127,3871],
  [7935,16382,15869,14841,13299,14319,12255,12191,7999]⟩
def configuration117 : TerminalData := ⟨117,
  [3647,7806,15868,15864,14833,15331,13263,9103,1823],
  [7935,16382,15869,15865,15347,15343,14303,10143,3903]⟩
def configuration119 : TerminalData := ⟨119,
  [7743,16126,32252,31224,29169,29667,26575,18319,3871],
  [16127,32766,32253,31225,29683,30703,28639,20383,7999]⟩
def configuration171 : TerminalData := ⟨171,
  [3711,7806,7420,14840,14833,13283,14279,10143,12063],
  [7935,8190,15868,14843,15347,14319,14303,12223,12159]⟩
def configuration175 : TerminalData := ⟨175,
  [7807,15998,15868,31224,29169,25571,26567,20383,24351],
  [16127,16382,32253,31227,29683,26607,28639,24511,24447]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem terminal85_checked : terminalCertificate configuration85=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem terminal87_checked : terminalCertificate configuration87=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem terminal117_checked : terminalCertificate configuration117=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem terminal119_checked : terminalCertificate configuration119=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem terminal171_checked : terminalCertificate configuration171=true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem terminal175_checked : terminalCertificate configuration175=true := by decide

/-- Each hard mask has certified forced-path balls, more than six times the
column capacity many selected rows, and no feasible (cap+1)-row column
under the stated input/output restrictions. -/
theorem hard_certificate {h : Nat} (hh : h∈hardMasks) :
    ∃ c : TerminalData, c.h=h ∧ terminalCertificate c=true := by
  simp only [hardMasks,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨configuration85,rfl,terminal85_checked⟩
  · exact ⟨configuration87,rfl,terminal87_checked⟩
  · exact ⟨configuration117,rfl,terminal117_checked⟩
  · exact ⟨configuration119,rfl,terminal119_checked⟩
  · exact ⟨configuration171,rfl,terminal171_checked⟩
  · exact ⟨configuration175,rfl,terminal175_checked⟩

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine
