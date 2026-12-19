from ctypes import CDLL,c_int,c_void_p,POINTER
from pivot_lift_hasse_dd import HasseDDRing
from mult7_fast_field import HasseDDRing as Field
L=CDLL('./libm5_native_ring.so')
Ptr=POINTER(c_int)
L.m5_ring_new.argtypes=[c_int,c_int,c_int,Ptr,Ptr];L.m5_ring_new.restype=c_void_p
L.m5_ring_mul.argtypes=[c_void_p,Ptr,Ptr,Ptr];L.m5_ring_mul.restype=None
class FastExt(HasseDDRing):
 def __init__(self,e,K,F,precision):
  super().__init__(e,1,F,precision)
  self.Int=c_int*(self.e*self.d)
  self.ptr=L.m5_ring_new(e,self.d,self.M,(c_int*(self.d+1))(*F),(c_int*self.d)(*K));self.f=Field(1,1,F)
 def mul(self,a,b):
  z=self.Int();L.m5_ring_mul(self.ptr,self.Int(*a),self.Int(*b),z);return tuple(z)
 def fmul(self,a,b):return self.f.fmul(a,b)
 def finv(self,a):return self.f.finv(a)
