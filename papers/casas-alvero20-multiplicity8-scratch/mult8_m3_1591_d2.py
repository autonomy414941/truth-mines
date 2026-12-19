from pivot_lift_unit import UnitRing
R=UnitRing(8,(1,18),(-5,3,1));R.pairs=[];R.hasse_mark=None
print(R.reject(1591,{8:0,9:1,10:2,12:0,13:2,17:1,18:2},[1]*3,[(1,0),(16,14),(0,1)],[9,11,11,11],6,8))
