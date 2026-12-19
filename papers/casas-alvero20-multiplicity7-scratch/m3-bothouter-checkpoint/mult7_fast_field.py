from ctypes import CDLL,c_int,c_void_p,POINTER
L=CDLL('./libmult7_fast_field.so')
A=POINTER(c_int)
L.ca_field_new.argtypes=[c_int,A];L.ca_field_new.restype=c_void_p
L.ca_field_mul.argtypes=[c_void_p,A,A,A];L.ca_field_mul.restype=None
L.ca_field_inv.argtypes=[c_void_p,A,A];L.ca_field_inv.restype=c_int
class HasseDDRing:
 def __init__(self,e,K,f):
  assert e==1 and K==1
  self.d=len(f)-1;self.Int=c_int*self.d
  self.ptr=L.ca_field_new(self.d,(c_int*len(f))(*f))
 def fadd(self,x,y,k=1):return tuple((a+k*b)%19 for a,b in zip(x,y))
 def fmul(self,x,y):
  z=self.Int();L.ca_field_mul(self.ptr,self.Int(*x),self.Int(*y),z);return tuple(z)
 def finv(self,x):
  z=self.Int();assert L.ca_field_inv(self.ptr,self.Int(*x),z);return tuple(z)
