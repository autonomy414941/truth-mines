"""Half-valuation and double-root ramification leaf certificates."""
from padic_lift import Ring

def half_inputs():
    # D=0: H13 and H16 are the exact center; H11 and H12 share a root.
    for c,es in [(12,(0,1,9,12,16)),(14,(0,1,6,14,17))]:
        for e in es:
            h=-7*pow((14*c*c+7*e*e)%19,-1,19)%19
            roots=[1,c]
            if e and e not in roots:roots.append(e)
            r={10:0,11:1,12:1,15:roots.index(e) if e else None}
            yield h,roots,r
    # D!=0: H10,H11,H13,H16 share a root, and pivot coordinate is D.
    for e in (2,3):
        h=-7*pow((9+5*e+7*e*e)%19,-1,19)%19
        yield h,[1,8,e],{10:0,11:0,12:1,13:0,15:2,16:0}


def check_half():
    answers=[]
    for h,roots,w in half_inputs():
        sq=[i for i in range(19) if i*i%19==h]
        if sq:
            R=Ring(2,1)
            points=[[(a*x%19,) for x in roots] for a in sq]
        else:
            R=Ring(2,1,(-h,0,1))
            points=[[(0,x) for x in roots]]
        for U in points:
            ans=R.reject(111,w,[1]*len(U),U,[4]+[6]*len(U),2)
            assert ans and ans[0]==2
            answers.append(ans[1])
    assert len(answers)==20
    assert [x[0] for x in answers]==[3,3,10,12,12,14,14,18,18,10,10,2,2,3,3,15,15,8,8,3]
    print('111 half-valuation:',len(answers),'rejected at digit 2',flush=True)


def check_double():
    cases=0
    for distinct in (False,True):
        # First two noncentral roots have residues 3,12 and are simple.
        # The third and optional fourth share residue 1, the double root.
        roots=[3,12,1]+([1] if distinct else [])
        a,c,d=roots.index(3),roots.index(12),roots.index(1)
        f=3 if distinct else d
        caseset=[None,a,c,d]+([f] if distinct else [])+['degree5']
        out=[]
        for e in caseset:
            if e=='degree5':
                R=Ring(5,7,(1,-8,5,-6,-2,1))
                U=[(v,0,0,0,0) for v in roots]+[(0,1,0,0,0)]
                e=len(U)-1
            else:
                R=Ring(5,7)
                U=[(v,) for v in roots]
            W={10:a,11:a,12:c,13:d,15:e,16:f}
            ans=R.reject(111,W,[1]*len(U),U,[6]+[9]*len(U),2)
            assert ans and ans[0]==(2 if distinct else 1)
            out.append(ans[1])
            cases+=1
        expected=([(12,),(5,),(5,),(18,),(18,),(12,7,16,9,12)] if distinct
                  else [(9,),(7,),(5,),(16,),(9,14,12,0,0)])
        assert [tuple(7*x%19 for x in v) for v in out]==expected, out
    print('111 outer double root:',cases,'rejected at indicated digits',flush=True)


if __name__=='__main__':
    check_half();check_double()
