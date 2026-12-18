from fractions import Fraction as Fr
S=Fr(4330127,5000000)   # rational approximation of sqrt(3)/2
CHARGES=[(Fr(1),(Fr(1),Fr(0),Fr(0))),
         (Fr(1),(Fr(-1,2),S,Fr(0))),
         (Fr(1),(Fr(-1,2),-S,Fr(0))),
         (Fr(4192,625),(Fr(0),Fr(0),Fr(3)))]
