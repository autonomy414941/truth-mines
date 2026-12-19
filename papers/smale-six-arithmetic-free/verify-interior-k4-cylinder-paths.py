"""Exact combinatorial checks for positive two-mass scaling paths."""
from itertools import combinations

def cube_path_survivors(bits, joined):
    x,y,h,v=bits[:4]
    e,d=bits[-2:] if joined else (v,bits[-1])
    T=(x,y,h)
    S=(v,e) if joined else (v,)
    def balanced(f):
        t,s,ts=f(T),f(S),f(T+S)
        A,B=2*x+t,2*v+s
        return A+B-ts-2*d==f((A,B))
    return balanced(min) and balanced(max)

def cubic_paths():
    # Terms of (x+y+v+h+o+d)(h*x-y*v)+h*o*d with coordinate names by index.
    positive=[(0,3,i) for i in range(6)]+[(3,4,5)]
    negative=[(1,2,i) for i in range(6)]
    possible=[]
    for ij in combinations(range(6),2):
        P={sum(i in ij for i in t) for t in positive}
        N={sum(i in ij for i in t) for t in negative}
        if P==N:
            possible.append(ij)
    assert possible==[(1,3),(2,3)]
    return possible

def main():
    ten=cubic_paths()
    five=[ij for ij in combinations(range(5),2)
          if cube_path_survivors([int(i in ij) for i in range(5)],False)]
    six=[ij for ij in combinations(range(6),2)
         if cube_path_survivors([int(i in ij) for i in range(6)],True)]
    assert five==[] and six==[(1,4),(2,4)]
    print('Cubic support:',ten,'; five-mass cube path:',five,'; six-mass cube path:',six)

if __name__=='__main__':
    main()
