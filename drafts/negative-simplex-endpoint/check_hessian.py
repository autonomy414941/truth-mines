"""Integer enclosure for two integrals over the unit coordinate simplex."""
n = 1024
scale = 10**12 * n**3

def square_bounds(i):
    a, b = (n - 2*i)**2, (n - 2*(i+1))**2
    return (0 if 2*i <= n <= 2*(i+1) else min(a,b), max(a,b))

def add(i, j, k, acc):
    p, pp = i*j*k, (i+1)*(j+1)*(k+1)
    q = max(n*n//3, 4*(i*i+j*j+k*k) - n*n)
    qq = 4*((i+1)**2+(j+1)**2+(k+1)**2) - n*n
    x, xx = square_bounds(i)
    y, yy = square_bounds(j)
    acc[0] += scale*p//qq**3
    acc[1] += 1+scale*pp//q**3
    acc[2] += scale*p*x*y//qq**5
    acc[3] += 1+scale*pp*xx*yy//q**5

bounds = [0]*4
for i in range(n):
    for j in range(n-i):
        add(i,j,n-1-i-j,bounds)
        if i+j<n-1:
            add(i,j,n-2-i-j,bounds)

dl, du, nl, nu = bounds
assert dl > 0 and 24*nl > du and 12*nu < dl
print(bounds)
