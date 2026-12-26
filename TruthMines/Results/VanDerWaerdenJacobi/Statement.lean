module

public import TruthMines.Core.Combinatorics.VanDerWaerden.Palette

/-!
# Two-prime lower bounds for van der Waerden numbers

`W r k` is the least interval length forcing a monochromatic arithmetic
progression of length `k` and positive step in every `r`-colouring.
All bounds below are **strict**.

| k | W 2 k | W 3 k | W 4 k | W 5 k | W 6 k |
|---|------:|------:|------:|------:|------:|
| 14 | 3809690 | 9718519190 | 2225540894510 | 95698258463930 | 5677354821895010 |
| 17 | 47737265 | 795827944815 | 1035372156204315 | 143916729712399785 | 17260689216082135365 |
| 20 | 552992759 | 42818782322129 | 119421583896417781 | 75355019438639619811 | 9246932662683525200611 |
| 24 | 11972487552 | 2947470792964224 | 32696293506352136832 | 22920101747952847919232 | 8049402409448313510259584 |
| 28 | 248142899440 | 341523290928562480 | 12653096405612311321520 | 39920519159706842219395600 | 57764991224095800691465433200 |
-/

@[expose] public section

namespace TruthMines.Results.VanDerWaerdenJacobi

open TruthMines.Core.Combinatorics.VanDerWaerden

def Claim.two_colours_14 : Prop := 3809690 < W 2 14
def Claim.two_colours_17 : Prop := 47737265 < W 2 17
def Claim.two_colours_20 : Prop := 552992759 < W 2 20
def Claim.two_colours_24 : Prop := 11972487552 < W 2 24
def Claim.two_colours_28 : Prop := 248142899440 < W 2 28

def Claim.three_colours_14 : Prop := 9718519190 < W 3 14
def Claim.four_colours_14 : Prop := 2225540894510 < W 4 14
def Claim.five_colours_14 : Prop := 95698258463930 < W 5 14
def Claim.six_colours_14 : Prop := 5677354821895010 < W 6 14

def Claim.three_colours_17 : Prop := 795827944815 < W 3 17
def Claim.four_colours_17 : Prop := 1035372156204315 < W 4 17
def Claim.five_colours_17 : Prop := 143916729712399785 < W 5 17
def Claim.six_colours_17 : Prop := 17260689216082135365 < W 6 17

def Claim.three_colours_20 : Prop := 42818782322129 < W 3 20
def Claim.four_colours_20 : Prop := 119421583896417781 < W 4 20
def Claim.five_colours_20 : Prop := 75355019438639619811 < W 5 20
def Claim.six_colours_20 : Prop := 9246932662683525200611 < W 6 20

def Claim.three_colours_24 : Prop := 2947470792964224 < W 3 24
def Claim.four_colours_24 : Prop := 32696293506352136832 < W 4 24
def Claim.five_colours_24 : Prop := 22920101747952847919232 < W 5 24
def Claim.six_colours_24 : Prop := 8049402409448313510259584 < W 6 24

def Claim.three_colours_28 : Prop := 341523290928562480 < W 3 28
def Claim.four_colours_28 : Prop := 12653096405612311321520 < W 4 28

def Claim.five_colours_of_four : Prop :=
  ∀ {n k : ℕ}, 27 ≤ k → n < W 4 k → 3155 * n < W 5 k

def Claim.six_colours_of_four : Prop :=
  ∀ {n k : ℕ}, 27 ≤ k → n < W 4 k → 1447 * (3155 * n) < W 6 k

def Claim.five_colours_28 : Prop := 39920519159706842219395600 < W 5 28
def Claim.six_colours_28 : Prop := 57764991224095800691465433200 < W 6 28

end TruthMines.Results.VanDerWaerdenJacobi
